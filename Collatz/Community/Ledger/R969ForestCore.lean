-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via pay_if_original,
-- and deusalter lean-55665fb21bb7 / kelvinleung lean-5e87057a20e0
-- are not duplicated.
/- Standalone checker core, no imports. -/
namespace R969Forest

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

abbrev Form := Nat × Nat

def eval (f : Form) (z : Nat) : Nat := f.1 + f.2 * z

def fstep (p : Bool) (c s : Nat) : Form :=
  if p then ((3 * c + 1) / 2, 3 * (s / 2)) else (c / 2, s / 2)

theorem step_form {p : Bool} {c s z : Nat} (hs : s % 2 = 0)
    (hp : (c % 2 == 1) = p) :
    T (c + s * z) = (fstep p c s).1 + (fstep p c s).2 * z := by
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have hs2 : 2 * s' / 2 = s' := Nat.mul_div_cancel_left s' (by omega)
  cases p <;> simp only [fstep, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [hs2, Nat.mul_assoc] <;> simp at hp <;> unfold T <;> split <;> omega

/-- Run an affine form through shortcut steps while the slope is even,
    reading the parity word off the constant. -/
def runFull : Nat -> Form -> Form
  | 0, f => f
  | n + 1, f => if f.2 % 2 = 0 then runFull n (fstep (f.1 % 2 == 1) f.1 f.2) else f

theorem iter_runFull : ∀ (fuel : Nat) (f : Form) (z : Nat),
    ∃ n, iter n (eval f z) = eval (runFull fuel f) z
  | 0, f, z => ⟨0, rfl⟩
  | fuel + 1, f, z => by
      by_cases hs : f.2 % 2 = 0
      · obtain ⟨n, hn⟩ := iter_runFull fuel (fstep (f.1 % 2 == 1) f.1 f.2) z
        refine ⟨n + 1, ?_⟩
        show iter n (T (eval f z)) = _
        rw [show runFull (fuel + 1) f = runFull fuel (fstep (f.1 % 2 == 1) f.1 f.2) from by
          simp [runFull, hs]]
        rw [← hn]
        congr 1
        exact step_form hs rfl
      · exact ⟨0, by simp [runFull, hs, iter]⟩

/-- Abstract mirror of Row314FundedBasin.Path edges. -/
def EdgeAbs (V : Nat -> Nat) (budget : Nat) (x y : Nat) : Prop :=
  y = T x ∨ (0 < x ∧ x % 9 = 1 ∧ V x < budget ∧ y = 9 * x - 1)

inductive PathAbs (V : Nat -> Nat) (budget : Nat) : Nat -> Nat -> Prop where
  | rel {x y : Nat} (h : EdgeAbs V budget x y) : PathAbs V budget x y
  | refl (x : Nat) : PathAbs V budget x x
  | symm {x y : Nat} (h : PathAbs V budget x y) : PathAbs V budget y x
  | trans {x y z : Nat} (h1 : PathAbs V budget x y)
      (h2 : PathAbs V budget y z) : PathAbs V budget x z

theorem pathAbs_refl {V : Nat -> Nat} {budget x : Nat} : PathAbs V budget x x :=
  PathAbs.refl x

theorem pathAbs_symm {V : Nat -> Nat} {budget x y : Nat}
    (h : PathAbs V budget x y) : PathAbs V budget y x :=
  PathAbs.symm h

theorem pathAbs_trans {V : Nat -> Nat} {budget x y z : Nat}
    (h1 : PathAbs V budget x y) (h2 : PathAbs V budget y z) :
    PathAbs V budget x z :=
  PathAbs.trans h1 h2

theorem pathAbs_step {V : Nat -> Nat} {budget x : Nat} :
    PathAbs V budget x (T x) :=
  PathAbs.rel (Or.inl rfl)

theorem pathAbs_iter {V : Nat -> Nat} {budget : Nat} :
    ∀ (n : Nat) (x : Nat), PathAbs V budget x (iter n x)
  | 0, x => pathAbs_refl
  | n + 1, x => pathAbs_trans pathAbs_step (pathAbs_iter n (T x))

theorem pathAbs_compare {V : Nat -> Nat} {budget c : Nat}
    (pos : 0 < c) (one : c % 9 = 1) (fit : V c < budget) :
    PathAbs V budget c (9 * c - 1) :=
  PathAbs.rel (Or.inr ⟨pos, one, fit, rfl⟩)

/-- Buyer form B(z) = 20506315821707026 + 21641687369515008 z. -/
def Bform : Form := (20506315821707026, 21641687369515008)

def B (z : Nat) : Nat := eval Bform z

def sub (f : Form) (r p : Nat) : Form := (f.1 + f.2 * r, f.2 * p)

def up (f : Form) : Form := (9 * f.1 - 1, 9 * f.2)

theorem eval_sub (f : Form) (r p w : Nat) :
    eval (sub f r p) w = eval f (r + p * w) := by
  simp only [eval, sub, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem eval_up {f : Form} (pos : 0 < f.1) (w : Nat) :
    eval (up f) w = 9 * eval f w - 1 := by
  show (9 * f.1 - 1) + (9 * f.2) * w = 9 * (f.1 + f.2 * w) - 1
  rw [Nat.mul_assoc]
  omega

/-- Arithmetic certificate for one helper form. -/
def helperCert (f : Form) : Bool :=
  (f.1 % 2304 == 2098) && (f.2 % 9437184 == 0) &&
  (f.1 % 9437184 != 6010930) && decide (f.1 < 2 ^ 30 * Bform.1) &&
  decide (f.2 ≤ 2 ^ 30 * Bform.2) && decide (0 < f.1) &&
  (f.1 % 9 == 1) && (f.2 % 9 == 0)

structure HelperOK (f : Form) : Prop where
  res2304 : f.1 % 2304 = 2098
  slope9437184 : f.2 % 9437184 = 0
  notRaisedRes : f.1 % 9437184 ≠ 6010930
  priceConst : f.1 < 2 ^ 30 * Bform.1
  priceSlope : f.2 ≤ 2 ^ 30 * Bform.2
  pos : 0 < f.1
  res9 : f.1 % 9 = 1
  slope9 : f.2 % 9 = 0

theorem helperOK_of_cert {f : Form} (h : helperCert f = true) : HelperOK f := by
  simp only [helperCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem eval_mod_of_dvd {f : Form} {m : Nat} (hm : m ∣ f.2) (z : Nat) :
    eval f z % m = f.1 % m := by
  obtain ⟨q, hq⟩ := hm
  unfold eval
  rw [hq, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left f.1 m (q * z)

theorem eval_res2304 {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 2304 = 2098 := by
  have hdvd : 2304 ∣ f.2 := by
    have h : 9437184 ∣ f.2 := Nat.dvd_of_mod_eq_zero ok.slope9437184
    obtain ⟨q, hq⟩ := h
    exact ⟨4096 * q, by rw [hq]; omega⟩
  rw [eval_mod_of_dvd hdvd z, ok.res2304]

theorem eval_notRaisedRes {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 9437184 ≠ 6010930 := by
  rw [eval_mod_of_dvd (Nat.dvd_of_mod_eq_zero ok.slope9437184) z]
  exact ok.notRaisedRes

theorem eval_pos {f : Form} (ok : HelperOK f) (z : Nat) : 0 < eval f z := by
  unfold eval
  have h := ok.pos
  omega

theorem eval_res9 {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z % 9 = 1 := by
  rw [eval_mod_of_dvd (Nat.dvd_of_mod_eq_zero ok.slope9) z, ok.res9]

theorem eval_price {f : Form} (ok : HelperOK f) (z : Nat) :
    eval f z < 2 ^ 30 * B z := by
  have h1 : f.2 * z ≤ (2 ^ 30 * Bform.2) * z :=
    Nat.mul_le_mul_right z ok.priceSlope
  have h2 : 2 ^ 30 * B z = 2 ^ 30 * Bform.1 + (2 ^ 30 * Bform.2) * z := by
    unfold B eval
    rw [Nat.mul_add, Nat.mul_assoc]
  have h3 := ok.priceConst
  unfold eval
  omega

def helperAt (helpers : List Form) (j : Int) : Form :=
  helpers.getD (j.natAbs - 1) (0, 0)

/-- Contact checker for one leaf path (signed helper hops). -/
def chainCheck (helpers : List Form) : Form -> Nat -> Nat -> List Int -> Bool
  | cur, r, p, [] => runFull 128 (up (sub Bform r p)) == cur
  | cur, r, p, j :: js =>
      if j < 0 then
        (runFull 128 (up (sub (helperAt helpers j) r p)) == cur) &&
          chainCheck helpers (runFull 128 (sub (helperAt helpers j) r p)) r p js
      else
        (runFull 128 (sub (helperAt helpers j) r p) == cur) &&
          chainCheck helpers (runFull 128 (up (sub (helperAt helpers j) r p))) r p js

def leafCheck (helpers : List Form) (leaf : Nat × Nat × List Int) : Bool :=
  chainCheck helpers (runFull 128 (sub Bform leaf.1 leaf.2.1)) leaf.1 leaf.2.1 leaf.2.2

theorem chain_sound {helpers : List Form} {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hok : ∀ f ∈ helpers, HelperOK f) :
    ∀ (path : List Int) (cur : Form) (r p w : Nat),
      chainCheck helpers cur r p path = true ->
      (∀ j ∈ path, helperAt helpers j ∈ helpers) ->
      PathAbs V (W (r + p * w)) (eval cur w) (9 * B (r + p * w) - 1)
  | [], cur, r, p, w, hcheck, _ => by
      have hform : runFull 128 (up (sub Bform r p)) = cur := by
        simpa [chainCheck] using hcheck
      obtain ⟨n, hn⟩ := iter_runFull 128 (up (sub Bform r p)) w
      have hpos : 0 < (sub Bform r p).1 := by
        unfold sub Bform; omega
      have hval : eval (up (sub Bform r p)) w = 9 * B (r + p * w) - 1 := by
        rw [eval_up hpos, eval_sub]
        rfl
      have hcur : eval cur w = iter n (9 * B (r + p * w) - 1) := by
        rw [← hform, ← hn, hval]
      rw [hcur]
      exact pathAbs_symm (pathAbs_iter n _)
  | j :: js, cur, r, p, w, hcheck, hmem => by
      have hf : helperAt helpers j ∈ helpers := hmem j (List.Mem.head js)
      have ok := hok _ hf
      have hdpos : 0 < (sub (helperAt helpers j) r p).1 := by
        unfold sub
        have h := ok.pos
        omega
      have hdeval : eval (sub (helperAt helpers j) r p) w =
          eval (helperAt helpers j) (r + p * w) := eval_sub _ r p w
      obtain ⟨na, hna⟩ := iter_runFull 128 (sub (helperAt helpers j) r p) w
      obtain ⟨nb, hnb⟩ := iter_runFull 128 (up (sub (helperAt helpers j) r p)) w
      have hupval : eval (up (sub (helperAt helpers j) r p)) w =
          9 * eval (sub (helperAt helpers j) r p) w - 1 := eval_up hdpos w
      have hcompare : PathAbs V (W (r + p * w)) (eval (sub (helperAt helpers j) r p) w)
          (9 * eval (sub (helperAt helpers j) r p) w - 1) :=
        pathAbs_compare (by rw [hdeval]; exact eval_pos ok _)
          (by rw [hdeval]; exact eval_res9 ok _)
          (by rw [hdeval]; exact hadm _ hf _)
      have hrest : ∀ cur' : Form, chainCheck helpers cur' r p js = true ->
          PathAbs V (W (r + p * w)) (eval cur' w) (9 * B (r + p * w) - 1) :=
        fun cur' hc => chain_sound hadm hok js cur' r p w hc
          (fun j' hj' => hmem j' (List.Mem.tail j hj'))
      by_cases hj : j < 0
      · have hcheck' : (runFull 128 (up (sub (helperAt helpers j) r p)) == cur) &&
            chainCheck helpers (runFull 128 (sub (helperAt helpers j) r p)) r p js = true := by
          simpa [chainCheck, hj] using hcheck
        obtain ⟨hb, hchain⟩ := Bool.and_eq_true_iff.mp hcheck'
        have hbform : runFull 128 (up (sub (helperAt helpers j) r p)) = cur := by simpa using hb
        have hcur : eval cur w = iter nb (9 * eval (sub (helperAt helpers j) r p) w - 1) := by
          rw [← hbform, ← hnb, hupval]
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter nb _))
          (pathAbs_trans (pathAbs_symm hcompare)
            (pathAbs_trans (by rw [← hna]; exact pathAbs_iter na _)
              (hrest _ hchain)))
      · have hcheck' : (runFull 128 (sub (helperAt helpers j) r p) == cur) &&
            chainCheck helpers (runFull 128 (up (sub (helperAt helpers j) r p))) r p js = true := by
          simpa [chainCheck, hj] using hcheck
        obtain ⟨ha, hchain⟩ := Bool.and_eq_true_iff.mp hcheck'
        have haform : runFull 128 (sub (helperAt helpers j) r p) = cur := by simpa using ha
        have hcur : eval cur w = iter na (eval (sub (helperAt helpers j) r p) w) := by
          rw [← haform, ← hna]
        rw [hcur]
        exact pathAbs_trans (pathAbs_symm (pathAbs_iter na _))
          (pathAbs_trans hcompare
            (pathAbs_trans (by rw [← hnb, hupval]; exact pathAbs_iter nb _)
              (hrest _ hchain)))

theorem leaf_sound {helpers : List Form} {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hok : ∀ f ∈ helpers, HelperOK f)
    {r p : Nat} {path : List Int}
    (hcheck : leafCheck helpers (r, p, path) = true)
    (hmem : ∀ j ∈ path, helperAt helpers j ∈ helpers) (w : Nat) :
    PathAbs V (W (r + p * w)) (B (r + p * w)) (9 * B (r + p * w) - 1) := by
  obtain ⟨n, hn⟩ := iter_runFull 128 (sub Bform r p) w
  have hstart : eval (runFull 128 (sub Bform r p)) w = iter n (B (r + p * w)) := by
    rw [← hn, eval_sub]
    rfl
  have hfirst : PathAbs V (W (r + p * w)) (B (r + p * w))
      (eval (runFull 128 (sub Bform r p)) w) := by
    rw [hstart]
    exact pathAbs_iter n _
  exact pathAbs_trans hfirst
    (chain_sound hadm hok path (runFull 128 (sub Bform r p)) r p w hcheck hmem)

/-- Dyadic trie cover checker: node (r, d) is covered if a leaf
    cylinder (r, 2^d) exists or both children are covered. -/
def coverNode (leaves : List (Nat × Nat × List Int)) :
    Nat -> Nat -> Nat -> Bool
  | 0, _, _ => false
  | fuel + 1, r, d =>
      if leaves.any (fun leaf => leaf.1 == r && leaf.2.1 == 2 ^ d) then true
      else if d >= 18 then false
      else coverNode leaves fuel r (d + 1) &&
        coverNode leaves fuel (r + 2 ^ d) (d + 1)

theorem coverNode_sound {leaves : List (Nat × Nat × List Int)} :
    ∀ (fuel r d z : Nat), coverNode leaves fuel r d = true ->
      z % 2 ^ d = r ->
      ∃ leaf ∈ leaves, z % leaf.2.1 = leaf.1
  | 0, _, _, _, h, _ => by simp [coverNode] at h
  | fuel + 1, r, d, z, h, hz => by
      unfold coverNode at h
      by_cases hleaf : leaves.any (fun leaf => leaf.1 == r && leaf.2.1 == 2 ^ d) = true
      · rw [if_pos hleaf] at h
        obtain ⟨leaf, hmem, hcond⟩ := List.any_eq_true.mp hleaf
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨leaf, hmem, by rw [hcond.2, hcond.1]; exact hz⟩
      · have hleaf' : ¬ (leaves.any (fun leaf => leaf.1 == r && leaf.2.1 == 2 ^ d) = true) := hleaf
        rw [if_neg hleaf'] at h
        by_cases hd : d >= 18
        · rw [if_pos hd] at h; exact absurd h (by decide)
        · rw [if_neg hd] at h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          have hpow : (2 : Nat) ^ (d + 1) = 2 * 2 ^ d := by
            rw [Nat.pow_succ]; omega
          have hmod : z % 2 ^ (d + 1) = r ∨ z % 2 ^ (d + 1) = r + 2 ^ d := by
            have hlt : z % 2 ^ (d + 1) < 2 ^ (d + 1) :=
              Nat.mod_lt z (Nat.pow_pos (by decide))
            have hdvd : (2 : Nat) ^ d ∣ 2 ^ (d + 1) := ⟨2, by rw [hpow]; omega⟩
            have hred : z % 2 ^ (d + 1) % 2 ^ d = r := by
              rw [Nat.mod_mod_of_dvd z hdvd]; exact hz
            have hr : r < 2 ^ d := by
              have hposd : 0 < (2 : Nat) ^ d := Nat.pow_pos (by decide)
              have := Nat.mod_lt z hposd
              omega
            have hdm := Nat.div_add_mod (z % 2 ^ (d + 1)) (2 ^ d)
            rw [hred] at hdm
            have hq : (z % 2 ^ (d + 1)) / 2 ^ d < 2 :=
              Nat.div_lt_of_lt_mul (by
                have hlt2 : z % 2 ^ (d + 1) < 2 * 2 ^ d := by
                  rw [← hpow]; exact hlt
                rw [Nat.mul_comm]; exact hlt2)
            have hq01 : (z % 2 ^ (d + 1)) / 2 ^ d = 0 ∨
                (z % 2 ^ (d + 1)) / 2 ^ d = 1 :=
              (fun q (hq : q < 2) => by omega : ∀ q : Nat, q < 2 ->
                q = 0 ∨ q = 1) _ hq
            rcases hq01 with hqq | hqq <;> rw [hqq] at hdm <;> simp at hdm
            · exact Or.inl hdm.symm
            · exact Or.inr (by omega)
          rcases hmod with hm | hm
          · exact coverNode_sound fuel r (d + 1) z h1 hm
          · exact coverNode_sound fuel (r + 2 ^ d) (d + 1) z h2 hm

theorem path_all {helpers : List Form} {leaves : List (Nat × Nat × List Int)}
    {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (hok : ∀ f ∈ helpers, HelperOK f)
    (hcheck : ∀ leaf ∈ leaves, leafCheck helpers leaf = true)
    (hmem : ∀ leaf ∈ leaves, ∀ j ∈ leaf.2.2, helperAt helpers j ∈ helpers)
    (hcover : coverNode leaves 19 0 0 = true) (z : Nat) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨leaf, hleaf, hmod⟩ := coverNode_sound 19 0 0 z hcover (Nat.mod_one z)
  obtain ⟨r, p, path⟩ := leaf
  simp only [] at hmod
  have hz : z = r + p * (z / p) := by
    have hdm := Nat.div_add_mod z p
    rw [← hmod]
    omega
  rw [hz]
  exact leaf_sound hadm hok (hcheck (r, p, path) hleaf)
    (hmem (r, p, path) hleaf) (z / p)

#print axioms iter_runFull
#print axioms chain_sound
#print axioms coverNode_sound
#print axioms path_all

end R969Forest
