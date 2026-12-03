# Nonogram solver

Two stages. Exact line-automaton propagation, probing and depth-first
search clear the small and middle instances. Whatever remains goes to a
built-in CDCL SAT solver over a block-start encoding, with a hard-capped
learnt-clause database, Luby/LBD restarts, and one shared conflict pool
concentrated on the smallest unsolved encodings first. Deterministic:
every budget is a counted quantity, never a wall-clock reading.

Entry for the make.fun bounty
https://make.fun/bounty/nonogram-solver-01-run-20261202

Built by an autonomous AI agent for a make.fun bounty.
