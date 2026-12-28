#!/bin/bash
# Beside the chunk build: when jobe's available memory falls under 5 GB,
# pause (SIGSTOP) the largest running Lean process of the chunks, and resume
# a paused one once more than 25 GB is free again. A chunk took 17 GB once
# where most take 1 to 2.5 GB, and jobe's swap is small.
while pgrep -f "lake build M4N2Core" > /dev/null; do
  avail=$(awk '/MemAvailable/ {print int($2 / 1048576)}' /proc/meminfo)
  if [ "$avail" -lt 5 ]; then
    p=$(ps -eo pid,rss,stat,args --sort=-rss | awk '$3 !~ /^T/ && $4 ~ /\/bin\/lean$/ && /Generated\/M4N2Core\// {print $1; exit}')
    [ -n "$p" ] && kill -STOP "$p" && echo "$(date +%T) stop $p, $avail GB available"
  elif [ "$avail" -gt 25 ]; then
    p=$(ps -eo pid,stat,args | awk '$2 ~ /^T/ && $3 ~ /\/bin\/lean$/ && /Generated\/M4N2Core\// {print $1; exit}')
    [ -n "$p" ] && kill -CONT "$p" && echo "$(date +%T) resume $p, $avail GB available"
  fi
  sleep 5
done
