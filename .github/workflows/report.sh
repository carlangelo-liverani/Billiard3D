#!/usr/bin/env bash
# Shows the errors kept in step.log on the page of the run (summary and annotations).
# Used by docs.yml; the argument is the name of the step.
touch step.log
{
  echo "== errors"
  grep -n -A 12 -E '✖|^error|[Ee]rror:|uncaught exception|could not|Could not' step.log | grep -v 'equational lemmas' | cut -c1-300 | head -n 60 || true
  echo "== end of the log ($(wc -l < step.log) lines)"
  tail -n 25 step.log | cut -c1-300
  echo "== machine"
  free -m || true
  df -h / | tail -1 || true
  sudo dmesg | grep -i -E 'out of memory|killed process|segfault' | tail -n 5 || true
} > report.txt
cat report.txt
{ echo "### $1"; echo '```'; cat report.txt; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
python3 - "$1" << 'EOF'
import sys
text = open('report.txt', encoding='utf-8', errors='replace').read()
for i in range(0, min(len(text), 18000), 3000):   # an annotation holds a few thousand characters
    part = text[i:i + 3000].replace('%', '%25').replace('\r', '').replace('\n', '%0A')
    print(f'::error title={sys.argv[1]} {i // 3000 + 1}::{part}')
EOF
