#!/bin/bash
# Beside the chunk build: when jobe's available memory falls under 4 GB,
# end (SIGTERM) the largest Lean process of the chunks. Lake marks that chunk
# failed and goes on with the others; a later `lake build` at a smaller
# width builds it. An earlier version paused the largest process instead,
# and at 08:31 it had paused all twelve, holding 44 GB that could only come
# free by resuming them. A chunk took 17 GB once where most take 1 to 2.5 GB,
# and jobe's swap is small.
while pgrep -f "lake build M4N2Core" > /dev/null; do
  avail=$(awk '/MemAvailable/ {print int($2 / 1048576)}' /proc/meminfo)
  if [ "$avail" -lt 4 ]; then
    line=$(ps -eo pid,rss,args --sort=-rss | awk '$3 ~ /\/bin\/lean$/ && /Generated\/M4N2Core\// {print; exit}')
    p=${line%% *}; p=$(echo "$line" | awk '{print $1}')
    mod=$(echo "$line" | grep -o 'Generated/M4N2Core/[A-Za-z0-9]*\.lean')
    if [ -n "$p" ] && kill -TERM "$p"; then
      echo "$(date +%T) end $p ($mod, $(echo "$line" | awk '{print int($2 / 1048576)}') GB), $avail GB available"
      echo "$mod" >> "$(dirname "$0")/memguard-ended.txt"
      sleep 10
    fi
  fi
  sleep 3
done
