#!/bin/zsh
# rk.sh SPEC PATTERNFILE [utmost rank flags...]: utmost rank with every line of
# PATTERNFILE (comments and blanks skipped) given as --closed.
spec=$1; file=$2; shift 2
args=()
while IFS= read -r l; do
  [[ -z "$l" || "$l" == \#* ]] && continue
  args+=(--closed "$l")
done < "$file"
exec "${0:A:h}/../../../target/release/utmost" rank "$spec" "${args[@]}" "$@"
