# Note for L3rRows (read first)

Your worktree file `Impl/BuildRep/Rows.lean` (2082 lines, from three earlier runs) is nearly there:
* compile errors are mechanical: at lines ~1626, 1662, 1696 helper lemmas are used without their
  implicit arguments `hyp` / `hτ` ("don't know how to synthesize implicit argument") — pass them
  explicitly (`(hyp := hyp) (hτ := hτ)`), or make those helpers take them explicitly;
* the main theorem `buildRep_rows` is still `sorry`.
Order: (1) make the file compile with only the main `sorry`; (2) prove the three conjuncts as
separate lemmas (`l3rr_inj` rowCol injective, `l3rr_support` support characterization,
`l3rr_vals` rowVal/rowAbs equations) and assemble. A copy of the draft is in
`briefs/drafts/L3rRows_partial.lean.txt` (in case your worktree is fresh).
