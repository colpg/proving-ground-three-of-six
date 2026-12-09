import Tap.Statements

/-- `sym 6` on two inputs is exclusive or; gate table 14 ("or") read at the output place
under two complement taps on both of its reads gives "not both", which is `sym 3`. -/
theorem Tap.small_or_nand : Tap.small_or_nand.Statement :=
  ⟨[⟨14, 0, 1⟩], by decide, by decide, ⟨⟨0, 1, 2⟩, ⟨1, 2, 2⟩, by decide +kernel⟩⟩
