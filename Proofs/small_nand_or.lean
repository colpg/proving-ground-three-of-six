import Tap.Statements

/-- Truth-table 7 is NAND. Complement each of its two input wires at the gate:
    NAND (not a) (not b) is OR a b. Both taps are before wire 2, the output. -/
theorem Tap.small_nand_or : Tap.small_nand_or.Statement :=
  ⟨[⟨7, 0, 1⟩], rfl, by decide +kernel,
   ⟨⟨0, 1, 2⟩, ⟨1, 2, 2⟩, by decide +kernel⟩⟩
