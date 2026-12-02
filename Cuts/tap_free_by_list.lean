import Tap.Statements
theorem Tap.tap_free_by_list (normal : Tap.tap_normalize_pair.Statement) (listed : Tap.tap_listed_sound.Statement) : Tap.tap_free_sound.Statement := by
  intro n gs out f rows yes agree a b claim
  have guard := yes
  simp only [Circuits.tapFreeB,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨u,hu,v,hv,co⟩ := normal n gs out f a b guard.1.1.1 guard.1.1.2 claim
  exact listed n gs out f rows yes agree u hu v hv co
