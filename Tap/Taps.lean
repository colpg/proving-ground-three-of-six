import Tap.Defs

/-!
# Taps

Take a circuit `D` and let some of the places that read one of its wires see something else in place of
that wire's value: always `false`, always `true`, or its complement. That is a **tap**. This file says
what a circuit computes under taps, and gives a check, `tapFreeB`, that Lean's kernel can run on a whole
table of circuits: it says `true` only if no two taps make the circuit compute a given function.

Why taps. Let a circuit `C` for a function of six bits be a smallest circuit `D` of that function with
one input fixed, plus two more gates that read that input. Where the input has the fixed value, `C` is
`D`. Where it has the other value, each of the two gates is a constant or the complement of the wire it
stands for, so the places that read it see `false`, `true` or the complement. So `C`, with the input at
its other value, is `D` with at most two taps.

A **place** is a number: `2 * i` is the first wire that gate number `i` reads, `2 * i + 1` its second,
and `2 * L` is the output of a circuit of `L` gates.
-/

namespace Circuits

/-- A tap: the wire, a set of places as the bits of a number, and what those places see in place of the
wire's value: `sub = 0` for `false`, `1` for `true`, anything else for the complement. A place is tapped
only if it is in the set and really reads that wire. -/
structure Tap where
  wire : Nat
  places : Nat
  sub : Nat

/-- What a tapped place sees where the wire's value is `v`. -/
def Tap.see (t : Tap) (v : Bool) : Bool :=
  if t.sub = 0 then false else if t.sub = 1 then true else !v

/-- What is read at place `p` from wire `w`, whose value is `v`, under the taps `ts`: the first tap on
wire `w` whose set holds `p` decides; with none, it is `v`. -/
def readAt : List Tap → Nat → Nat → Bool → Bool
  | [], _, _, v => v
  | t :: ts, p, w, v => if t.wire = w ∧ t.places.testBit p = true then t.see v else readAt ts p w v

/-- Gate number `i` under taps: as `Gate.eval`, but each of its two wires is read through `readAt`. -/
def Gate.evalTapped (ts : List Tap) (i : Nat) (g : Gate) (w : List Bool) : Bool :=
  g.op.testBit (2 * (readAt ts (2 * i) g.a (w.getD g.a false)).toNat
    + (readAt ts (2 * i + 1) g.b (w.getD g.b false)).toNat)

/-- All wire values of the tapped circuit: the gates `gs` are numbered from `i`, and `w` holds the
wires before them. -/
def runTappedFrom (ts : List Tap) : Nat → List Gate → List Bool → List Bool
  | _, [], w => w
  | i, g :: gs, w => runTappedFrom ts (i + 1) gs (w ++ [g.evalTapped ts i w])

/-- The value of the tapped circuit on the input `x`, read at wire `out`. The output is a place too. -/
def valueTapped (ts : List Tap) (gs : List Gate) (out : Nat) (x : List Bool) : Bool :=
  readAt ts (2 * gs.length) out ((runTappedFrom ts 0 gs x).getD out false)

/-- The circuit `gs`, read at `out`, under the taps `ts`, agrees with `f` on every input of length `n`. -/
def ComputesTapped (n : Nat) (gs : List Gate) (out : Nat) (ts : List Tap) (f : List Bool → Bool) : Prop :=
  ∀ k, k < 2 ^ n → valueTapped ts gs out (bits n k) = f (bits n k)

instance (n : Nat) (gs : List Gate) (out : Nat) (ts : List Tap) (f : List Bool → Bool) :
    Decidable (ComputesTapped n gs out ts f) := by
  unfold ComputesTapped; infer_instance

/-- No two taps make the circuit compute `f`. (A tap with an empty set of places does nothing, so this
covers one tap and no tap as well.) -/
def TapFree (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Prop :=
  ∀ a b : Tap, ¬ ComputesTapped n gs out [a, b] f

-- With no tap the circuit is itself.
example : runTappedFrom [] 0 [⟨6, 0, 1⟩, ⟨8, 2, 3⟩] [true, false] = run [⟨6, 0, 1⟩, ⟨8, 2, 3⟩] [true, false] := by decide
-- The majority of three bits, with the place where its last gate reads wire 4 seeing the complement.
example : valueTapped [⟨4, 2 ^ 6, 2⟩] [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨6, 4, 5⟩] 6 [true, true, false] = false := by decide
-- A set of places that does not read the tap's wire changes nothing.
example : valueTapped [⟨4, 2 ^ 0, 1⟩] [⟨6, 0, 1⟩, ⟨2, 2, 3⟩, ⟨14, 0, 3⟩, ⟨6, 4, 5⟩] 6 [true, true, false] = true := by decide

/-! ## The check

All pairs of taps are tried at once. With `t` taps to choose from there are `t * t` pairs, and a number
of `S = t * t` bits holds one bit for each pair: bit `i * t + j` is for the pair of tap number `i`, then
tap number `j`. A wire's value on one input, for every pair at once, is such a number, and a gate works
on all pairs with a few operations on whole numbers. The inputs are gone through one at a time, and the
pairs still agreeing with `f` are kept. If none is left, no pair computes `f`.

**How the taps are numbered.** Number 0 is the tap that does nothing. Then come the taps on wire 0, on
wire 1, and so on, as `tapsOf` lists them. If `k` places read a wire, its taps are numbered from that
wire's first number `off`: the tap with set number `q` (from 1 to `2 ^ k - 1`) and substitute class `c`
(0 for `false`, 1 for `true`, 2 for the complement) has number `off + 3 * (q - 1) + c`. Set number `q`
holds the place that is number `e` among the `k` places of the wire, in order, when bit `k - 1 - e` of
`q` is set. The check never builds the list of taps; it works with these numbers.

Much of what follows is written so that a value is worked out once and then used many times
(`withNat`, and functions that hand their result to the rest of the work). That is a matter of speed
only. What the check means is the problem `tap_free_sound` of this goal.
-/

/-- `k v`, with `v` worked out once before `k` runs. The value is `k v`. -/
def withNat {α : Type} (v : Nat) (k : Nat → α) : α :=
  match v with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

/-- The places among gates numbered from `i` that read wire `s`. -/
def placesFrom : Nat → List Gate → Nat → List Nat
  | _, [], _ => []
  | i, g :: gs, s =>
    (if g.a = s then [2 * i] else []) ++ (if g.b = s then [2 * i + 1] else []) ++ placesFrom (i + 1) gs s

/-- The places that read wire `s` in the circuit `gs` read at `out`, in order. -/
def placesOf (gs : List Gate) (out s : Nat) : List Nat :=
  placesFrom 0 gs s ++ (if out = s then [2 * gs.length] else [])

/-- Every set of the given places, as the bits of a number; the empty set comes first. -/
def subsets : List Nat → List Nat
  | [] => [0]
  | p :: ps => subsets ps ++ (subsets ps).map (· ||| (1 <<< p))

/-- The taps on wire `s`: every non-empty set of the places that read it, with each of the three
substitutes. -/
def tapsOn (gs : List Gate) (out s : Nat) : List Tap :=
  ((subsets (placesOf gs out s)).filter (· != 0)).flatMap fun m => [⟨s, m, 0⟩, ⟨s, m, 1⟩, ⟨s, m, 2⟩]

/-- The taps of a circuit with `wires` wires, in the order of their numbers. -/
def tapsOf (gs : List Gate) (out wires : Nat) : List Tap :=
  ⟨0, 0, 0⟩ :: (List.range wires).flatMap (tapsOn gs out)

/-- How many places read each wire, eight bits a wire. -/
def fanoutsP (out : Nat) : List Gate → Nat
  | [] => Nat.shiftLeft 1 (Nat.mul 8 out)
  | g :: gs => Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 8 g.a)) (Nat.shiftLeft 1 (Nat.mul 8 g.b))) (fanoutsP out gs)

/-- For the wires `W - k` to `W - 1`: the first tap number of each, 32 bits a wire, and the number of
taps in all. `acc` is the next tap number and `pk` the fields so far. -/
def offsetsK {α : Type} (fanP W : Nat) : Nat → Nat → Nat → (Nat → Nat → α) → α
  | 0, acc, pk, kont => kont pk acc
  | k + 1, acc, pk, kont =>
    withNat (Nat.add acc (Nat.mul 3 (Nat.sub (Nat.pow 2 (Nat.land (Nat.shiftRight fanP (Nat.mul 8 (Nat.sub W (Nat.succ k)))) 255)) 1))) fun acc' =>
    withNat (Nat.lor pk (Nat.shiftLeft acc (Nat.mul 32 (Nat.sub W (Nat.succ k))))) fun pk' => offsetsK fanP W k acc' pk' kont

/-- One bit in each of `k` fields of width `t`: bit `i * t` for every `i < k`. -/
def lowBits (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (lowBits t k) (Nat.shiftLeft 1 (Nat.mul k t))

/-- `x <<< (3 * q * w)` for every `q` below `2 ^ k` whose bit `e` is set, all together. -/
def pat (x w e : Nat) : Nat → Nat
  | 0 => x
  | b + 1 => withNat (pat x w e b) fun P =>
      if b = e then Nat.shiftLeft P (Nat.mul (Nat.mul (Nat.pow 2 b) 3) w)
      else Nat.lor P (Nat.shiftLeft P (Nat.mul (Nat.mul (Nat.pow 2 b) 3) w))

/-- For one place: the pairs of taps in which the place sees `true` (`k1`), and two more numbers `kc`
and `kx` such that, where the wire's value is `v`, the place sees `k1 ||| (kc ^^^ (v &&& kx))`. The
place is number `e` among the `k` places that read its wire, whose taps are numbered from `off`.
(`blk` is `t` ones and `low` is `lowBits t t`: the pairs with first tap `i` are
`blk <<< (i * t)`, those with second tap `j` are `low <<< j`.) -/
def selK {α : Type} (t all blk low off k e : Nat) (kont : Nat → Nat → Nat → α) : α :=
  withNat (Nat.shiftLeft (Nat.shiftRight (pat blk t (Nat.sub (Nat.sub k 1) e) k) (Nat.mul 3 t)) (Nat.mul off t)) fun abase =>
  withNat (Nat.shiftLeft (Nat.shiftRight (pat low 1 (Nat.sub (Nat.sub k 1) e) k) 3) off) fun bbase =>
  withNat (Nat.xor all (Nat.lor (Nat.lor abase (Nat.shiftLeft abase t)) (Nat.shiftLeft abase (Nat.mul 2 t)))) fun an =>
  withNat (Nat.lor (Nat.shiftLeft abase t) (Nat.land an (Nat.shiftLeft bbase 1))) fun k1 =>
  withNat (Nat.lor (Nat.shiftLeft abase (Nat.mul 2 t)) (Nat.land an (Nat.shiftLeft bbase 2))) fun kc =>
  withNat (Nat.xor kc (Nat.land an (Nat.xor all (Nat.lor (Nat.lor bbase (Nat.shiftLeft bbase 1)) (Nat.shiftLeft bbase 2))))) fun kx =>
    kont k1 kc kx

/-- A gate made ready: how far back its two wires are in the list of wires, the newest first (`ia`,
`ib`), the three numbers of each of its two places, and its table as four numbers: with the values `a`
and `b` the gate gives `m0 ^^^ (b &&& x01) ^^^ (a &&& (m02 ^^^ (b &&& xx)))`. -/
structure SGate where
  ia : Nat
  ib : Nat
  ka1 : Nat
  kac : Nat
  kax : Nat
  kb1 : Nat
  kbc : Nat
  kbx : Nat
  m0 : Nat
  x01 : Nat
  m02 : Nat
  xx : Nat

/-- Bit `i` of `x`, as all pairs or none. -/
def bitAll (all x i : Nat) : Nat := Nat.mul all (Nat.land (Nat.shiftRight x i) 1)

/-- The gates `gs`, numbered from `i`, made ready. `cntP` counts, eight bits a wire, the places met so
far that read each wire; `fanP` and `offP` are the fields of `fanoutsP` and `offsetsK`. -/
def prepareK {α : Type} (n t all blk low fanP offP : Nat) : Nat → Nat → List Gate → (Nat → List SGate → α) → α
  | _, cntP, [], kont => kont cntP []
  | i, cntP, g :: gs, kont =>
    selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 g.a)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 g.a)) 255)
        (Nat.land (Nat.shiftRight cntP (Nat.mul 8 g.a)) 255) fun ka1 kac kax =>
    withNat (Nat.add cntP (Nat.shiftLeft 1 (Nat.mul 8 g.a))) fun cnt1 =>
    selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 g.b)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 g.b)) 255)
        (Nat.land (Nat.shiftRight cnt1 (Nat.mul 8 g.b)) 255) fun kb1 kbc kbx =>
    withNat (Nat.add cnt1 (Nat.shiftLeft 1 (Nat.mul 8 g.b))) fun cnt2 =>
    withNat (bitAll all g.op 0) fun m0 =>
    withNat (Nat.xor m0 (bitAll all g.op 1)) fun x01 =>
    withNat (Nat.xor m0 (bitAll all g.op 2)) fun m02 =>
    withNat (Nat.xor (Nat.xor x01 (bitAll all g.op 2)) (bitAll all g.op 3)) fun xx =>
    withNat (Nat.sub (Nat.sub (Nat.add n i) 1) g.a) fun ia => withNat (Nat.sub (Nat.sub (Nat.add n i) 1) g.b) fun ib =>
    withNat (Nat.succ i) fun i' =>
      prepareK n t all blk low fanP offP i' cnt2 gs fun cntF rest =>
        kont cntF (⟨ia, ib, ka1, kac, kax, kb1, kbc, kbx, m0, x01, m02, xx⟩ :: rest)

/-- Entry number `k` of a list of numbers, 0 if there is none. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nth xs k

/-- All wires after the gates `gs`, for every pair at once. `w` holds the wires before them, the newest
first. -/
def runS : List SGate → List Nat → List Nat
  | [], w => w
  | g :: gs, w =>
    withNat (Nat.lor g.kb1 (Nat.xor g.kbc (Nat.land (nth w g.ib) g.kbx))) fun rb =>
    withNat (Nat.xor (Nat.xor g.m0 (Nat.land rb g.x01))
        (Nat.land (Nat.lor g.ka1 (Nat.xor g.kac (Nat.land (nth w g.ia) g.kax))) (Nat.xor g.m02 (Nat.land rb g.xx)))) fun v =>
      runS gs (v :: w)

/-- The `n` input wires on input number `r`, the newest first: every pair sees the same bit. -/
def inputsS (all r : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => bitAll all r n :: inputsS all r n

/-- The pairs that give the value `want` on input number `r`. `io` says how far back the output wire
is among all wires, and `ko1`, `koc`, `kox` are the three numbers of the output place. -/
def agreeS (all n : Nat) (gs : List SGate) (io ko1 koc kox : Nat) (r : Nat) (want : Bool) : Nat :=
  match want with
  | true => Nat.lor ko1 (Nat.xor koc (Nat.land (nth (runS gs (inputsS all r n)) io) kox))
  | false => Nat.xor all (Nat.lor ko1 (Nat.xor koc (Nat.land (nth (runS gs (inputsS all r n)) io) kox)))

/-- The pairs among `alive` that give the listed value on every listed input. It stops when none is left. -/
def surviveS (all n : Nat) (gs : List SGate) (io ko1 koc kox : Nat) : List (Nat × Bool) → Nat → Nat
  | [], alive => alive
  | (r, want) :: rest, alive =>
    match Nat.land alive (agreeS all n gs io ko1 koc kox r want) with
    | 0 => 0
    | a + 1 => surviveS all n gs io ko1 koc kox rest (Nat.succ a)

/-- Every gate reads two earlier wires; the gates' own wires start at `i`. -/
def wiredFrom : Nat → List Gate → Bool
  | _, [] => true
  | i, g :: gs => decide (g.a < i) && decide (g.b < i) && wiredFrom (i + 1) gs

/-- **The check.** `rows` lists inputs with a value for each: the pair `(r, b)` says that on the input
given by the `n` low bits of `r` the value should be `b`. The check is `true` only if every gate reads
earlier wires, `out` is a wire, there are at most 100 gates, and no pair of taps makes the circuit give
the listed value on every listed input. Which inputs are listed, and in what order, is a matter of
speed: the inputs that rule out the most pairs should come first. -/
def tapFreeB (n : Nat) (gs : List Gate) (out : Nat) (rows : List (Nat × Bool)) : Bool :=
  wiredFrom n gs && decide (out < n + gs.length) && decide (gs.length ≤ 100) &&
  withNat gs.length fun L => withNat (Nat.add n L) fun W =>
  withNat (fanoutsP out gs) fun fanP =>
  offsetsK fanP W W 1 0 fun offP t =>
  decide (t < 2 ^ 32) &&
  withNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul t t)) 1) fun all =>
  withNat (Nat.sub (Nat.shiftLeft 1 t) 1) fun blk =>
  withNat (lowBits t t) fun low =>
  prepareK n t all blk low fanP offP 0 0 gs fun cntF sgs =>
  selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 out)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 out)) 255)
      (Nat.land (Nat.shiftRight cntF (Nat.mul 8 out)) 255) fun ko1 koc kox =>
  withNat (Nat.sub (Nat.sub W 1) out) fun io =>
    surviveS all n sgs io ko1 koc kox rows all == 0

/-- The values of `f` on the inputs numbered in `order`, as `tapFreeB` wants them. -/
def rowsOf (n : Nat) (f : List Bool → Bool) (order : List Nat) : List (Nat × Bool) :=
  order.map fun r => (r, f (bits n r))

/-- A circuit of `k` gates from one number: twelve bits a gate, the table in the low four, then the first
wire, then the second; the first gate in the lowest twelve bits. Each field is worked out once. -/
def unpackK {α : Type} : Nat → Nat → (List Gate → α) → α
  | 0, _, k => k []
  | n + 1, x, k =>
    withNat (x % 16) fun op => withNat ((x / 16) % 16) fun a => withNat ((x / 256) % 16) fun b =>
    withNat (x / 4096) fun x' => unpackK n x' fun rest => k (⟨op, a, b⟩ :: rest)

/-- The same circuit, plainly. -/
def unpack : Nat → Nat → List Gate
  | 0, _ => []
  | n + 1, x => ⟨x % 16, (x / 16) % 16, (x / 256) % 16⟩ :: unpack n (x / 4096)

end Circuits
