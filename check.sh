#!/bin/sh
# Run with sh check.sh.
set -eu
export CC=cc
export LC_ALL=C
cd "$(dirname "$0")"
runlean() {
  lean -j1 -DElab.async=false "$@"
}
version=$(runlean --version)
case "$version" in
  "Lean (version 4.19.0,"*) ;;
  *) echo "$version" >&2; exit 1 ;;
esac
bad='(^|[^[:alnum:]_])(sorry|admit|axiom|axioms|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool|ofReduceNat|notation|macro|macro_rules|syntax|elab|run_tac|run_cmd|extern|opaque|partial|nonrec|implementedBy|declare_syntax_cat|builtin_initialize|initialize|csimp)([^[:alnum:]_]|$)'
if grep -En "$bad" lean/*.lean; then exit 1; else test "$?" = 1; fi
build=$(mktemp -d .lean-check.XXXXXX)
cleanup() {
  rm -f "$build"/*.lean "$build"/*.olean "$build"/*.log
  rmdir "$build"
}
trap cleanup 0
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$build"/
(
  cd "$build"
  export LEAN_PATH=.
  for unit in Cone Cover Tables Splits0 Splits1 Splits2 Splits3 Splits4 Splits5 Complete Geometry ContactChecks SepChecks Checks Main Line Support Frame Basis Weights Pyramid Solids Pose Approach Collision Isolation Motion Result; do
    echo "Checking $unit"
    runlean -DwarningAsError=true -o "$unit.olean" "$unit.lean"
  done
  set -- Lock.rigidity Lock.example_split Lock.generators Lock.contact_planes Lock.strict_planes Lock.separation Lock.removal Lock.sizes Lock.blocks_sound Lock.sound Lock.complete Lock.shared Lock.all_sides Lock.frames Lock.checked Lock.reconstruct Lock.spans Lock.perturb Lock.perturb_pyramid Lock.pyramid Lock.penetrate Lock.disjoint Lock.solid Lock.blend_inside Lock.act_blend Lock.no_crossing Lock.moment Lock.screw_row Lock.exact_cone Lock.isolation Lock.home_near Lock.start_ok Lock.open_near Lock.open_away Lock.immobile Lock.two_hands Lock.motion_example Lock.assembly
  echo 'import Result' > Audit.lean
  for claim do echo "#print axioms $claim" >> Audit.lean; done
  runlean Audit.lean > audit.log
  cat audit.log
  awk -v count="$#" '
    /does not depend on any axioms$/ {n++; next}
    /depends on axioms: \[/ {
      n++
      sub(/^.*depends on axioms: \[/,"")
      if (!sub(/\]$/,"")) exit 1
      m=split($0,parts,/, */)
      for(i=1;i<=m;i++)
        if(parts[i]!="propext" && parts[i]!="Quot.sound" && parts[i]!="Classical.choice") exit 1
      next
    }
    {exit 1}
    END {if(n!=count) exit 1}
  ' audit.log
  reject() {
    sed "$1" Result.lean > Broken.lean
    if cmp -s Result.lean Broken.lean; then echo "Missing mutation $1"; exit 1; fi
    if runlean Broken.lean > broken.log 2>&1; then echo "Accepted mutation $1"; exit 1; fi
    grep -Eq 'Broken.lean:[0-9]+:[0-9]+: error:' broken.log || { cat broken.log; exit 1; }
    if grep -Ei 'timeout|heartbeat|memory|stack overflow|unknown module' broken.log; then exit 1; fi
    echo "Rejected $1"
  }
  reject 's/∃ i, i < 26/∃ i, i < 27/'
  reject 's/= timesV (ofZ 1) p/= timesV (ofZ 2) p/'
  reject 's/(body i).length = 60/(body i).length = 59/'
)

