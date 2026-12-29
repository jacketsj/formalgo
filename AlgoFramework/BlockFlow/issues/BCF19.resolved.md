# Manager revision of BCF19 and BCF62

Use the same dyadic enclosures for the refinement parameters in
`Call.params` and `Raw.params`. Exact square roots in the old choices
would require a primitive outside the arithmetic interface. The bounds
in BCF73 imply the existing validity and size contracts. Only the proof
of the corresponding parameter estimate changes in BCF41.

Both paths must use the same formulas for the retry coupling. The
public hypotheses and conclusion are unchanged.
