#!/bin/sh
# Run from the project root. Optionally pass the path to the original LaTeX file.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake build Gyires.Core
lake env lean AuditCore.lean
lake env lean AuditFive.lean
lake build
lake env lean AuditStatements.lean
echo "Four statement checks passed"
lake env lean Audit.lean
lake env lean AuditAll.lean > "$tmp" || { cat "$tmp"; exit 1; }
python3 check_audit.py "$tmp"
python3 certificate/verify.py "$@"
