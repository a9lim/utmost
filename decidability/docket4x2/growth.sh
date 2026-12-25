#!/bin/zsh
# growth.sh LIST SPAN: slowest halt and unresolved starts by span, over the
# default closed set, for each machine of LIST (first column).
root=${0:A:h:h:h}
cut -f1 $1 | while read -r spec; do
  [[ -z $spec || $spec == machine ]] && continue
  out=$(timeout 60 $root/target/release/examples/docket $spec --growth $2 2>&1)
  sides=$(print -r -- $out | grep -o 'sides=[0-9x]*' | head -1)
  halt=$(print -r -- $out | grep 'slowest halt' | sed 's/.*: //')
  open=$(print -r -- $out | grep 'unresolved:' | sed 's/.*: //')
  print -r -- "$spec\t$sides\thalt: $halt\topen: $open"
done
