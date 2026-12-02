import Tap.Statements
-- The 13-gate circuit is from colpg/proving-ground-results, certificates/threshold-three-of-six/upper_bound.json, found by evolve5.c.
theorem Tap.up_six : Tap.up_six.Statement :=
  ⟨[⟨9,1,4⟩, ⟨14,2,5⟩, ⟨8,5,2⟩, ⟨6,6,0⟩, ⟨9,9,7⟩, ⟨9,0,1⟩, ⟨9,9,3⟩, ⟨14,10,12⟩, ⟨7,6,11⟩, ⟨7,14,13⟩, ⟨8,8,12⟩, ⟨6,9,15⟩, ⟨14,16,17⟩],18,by decide,by decide +kernel⟩
