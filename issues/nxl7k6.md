lean-tui: prove that readInput decodes any split of a stream as the whole
Seen in item l2px4z (Tui/Input.lean:75-102, README "What is proved" vs "lake test"): the decoder's key contract, that a sequence cut by a read is handed back as pending and every split of a byte stream into two reads decodes as the whole, is checked only by `lake test`, not as a theorem.
Proposal: a theorem `readInput` over `pending ++ a` then `b` equals the decode of `a ++ b` (inputs concatenated, same pending), next to `readInput`, listed in README. Pure; no API change.
