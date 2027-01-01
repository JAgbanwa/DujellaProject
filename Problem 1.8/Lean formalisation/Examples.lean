import D18

/-! Executable illustrations. The proofs and audit do not depend on these printouts. -/
open D18

-- A squared radius of 3 excludes every witness at 2. At 4 one exists.
#eval search 2 3
#eval search 2 4
-- Illustrate the three possible outcomes of the partial classifier.
#eval classify (⟨1,1⟩ : R) 4
#eval classify 2 4
#eval classify (-1) 4
-- This input is in the residual set and has an explicit witness.
#eval squareB (⟨3,1⟩ * ⟨0,-2⟩ + (⟨5,6⟩ : R))
-- The last residual row cannot come from the exceptional conic.
#eval conicSearch ⟨44,12⟩
#eval (generate 2 3 11).contains (1 : R)
