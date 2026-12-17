#!/usr/bin/env bash
set -euo pipefail
shopt -s nullglob dotglob

[[ $(basename "$PWD") == MyProject ]] || exit 1

apply=false
[[ "${1:-}" == "--apply" ]] && apply=true

archive="../tmp/MyProject-cleanup-$(date +%Y%m%d-%H%M%S)-$$"

move() {
    [[ -e "$1" || -L "$1" ]] || return 0
    printf '%s -> %s\n' "$1" "$2"
    if $apply; then
        mkdir -p -- "$(dirname -- "$2")"
        mv -nT -- "$1" "$2"
    fi
}

stash() { move "$1" "$archive/$1"; }

# Find imported modules
imports=$(awk '$1=="import" {for(i=2;i<=NF;i++) print $i}' \
    ./*.lean ./polys/*.lean ../*.lean)

imported() {
    grep -Fxq -e "MyProject.$1" -e "$1" <<< "$imports"
}

# Keep the newest Markov brothers proof
latest=""
for f in markov_brothers_final.lean markov_brothers2.lean markov_brothers.lean; do
    [[ -f "$f" ]] || continue
    if [[ -z "$latest" || "$f" -nt "$latest" ]]; then
        latest=$f
    fi
done

for f in markov_brothers_final.lean markov_brothers2.lean markov_brothers.lean; do
    [[ -f "$f" && "$f" != "$latest" ]] || continue
    if ! imported "${f%.lean}"; then
        stash "$f"
    fi
done

# Keep the newest ideal.lean at the root
if [[ -f polys/ideal.lean ]] && ! imported polys.ideal; then
    if [[ ! -f ideal.lean || polys/ideal.lean -nt ideal.lean ]]; then
        stash ideal.lean
        move polys/ideal.lean ideal.lean
    else
        stash polys/ideal.lean
    fi
fi

# Archive older thesis materials and backups
for f in 00_Intro_Pages Appendices Chapters Images ref.bib \
         output.tex symmetrization.tex promise_or_proof_chapter.tex \
         symmetrization_bak.md promise_or_proof_chapter_bak.md \
         trash.txt tmp -; do
    stash "$f"
done

# Organize notes
for f in *.md *.txt note.pdf; do
    case "$f" in
        README.md|symmetrization_bak.md|promise_or_proof_chapter_bak.md|trash.txt)
            continue ;;
    esac
    move "$f" "notes/$f"
done

# Organize references
for f in bs3a07l9-10.pdf nagata.pdf \
    "Index of _users_radin_teaching_26f_362M_lectures.html" \
    "Index of _users_radin_teaching_26f_362M_lectures_files"; do
    move "$f" "references/$f"
done

echo "Archive: $archive"