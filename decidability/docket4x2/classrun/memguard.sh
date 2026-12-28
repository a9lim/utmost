#!/bin/bash
# Beside the chunk build: when jobe's available memory falls under 5 GB,
# pause (SIGSTOP) the largest running Lean process of the chunks, and resume
# it once more than 25 GB is free again. It resumes only what it paused, so
# a pause of the whole build by its process group stays a pause. A chunk took
# 17 GB once where most take 1 to 2.5 GB, and jobe's swap is small.
paused=()
while pgrep -f "lake build M4N2Core" > /dev/null; do
  avail=$(awk '/MemAvailable/ {print int($2 / 1048576)}' /proc/meminfo)
  if [ "$avail" -lt 5 ]; then
    p=$(ps -eo pid,rss,stat,args --sort=-rss | awk '$3 !~ /^T/ && $4 ~ /\/bin\/lean$/ && /Generated\/M4N2Core\// {print $1; exit}')
    if [ -n "$p" ] && kill -STOP "$p"; then
      paused+=("$p"); echo "$(date +%T) pause $p, $avail GB available"
    fi
  elif [ "$avail" -gt 25 ] && [ ${#paused[@]} -gt 0 ]; then
    p=${paused[0]}; paused=("${paused[@]:1}")
    kill -CONT "$p" 2>/dev/null && echo "$(date +%T) resume $p, $avail GB available"
  fi
  sleep 5
done
