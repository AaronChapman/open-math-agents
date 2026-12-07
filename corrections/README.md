# Corrected Lean overlays (not mergeable via `statements/`)

Files here are **review overlays** for problems that already have a formal-conjectures /
catalogue statement. Merger lint rejects `statements/<id>.lean` unless `id` is still
waiting for a first statement (`is_extra`).

Pattern: keep the corrected Lean on a branch + cite it from a Review issue
(see #163451). Do **not** open a `statements/` PR for these ids.

Desk reopen for mis-stated `Erdos142.erdos_142` is tracked in #38561 / #141399.
Primary submission for the corrected Draft A ask: #219436.
