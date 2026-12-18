import Collatz.Community.Ledger.Row314RegisteredCarryWallet

/-!
# Signed Carry buyers on row 314

A registered Carry chart may reach a source head only up to a factor of three. Write `X` for
the source head of one arm (24 steps after the start) and `Y` for the donor head.

* sign `0`: `Y = X`, the arm meets on every lift;
* sign `+`: `Y = 3*X+2`, an expansion;
* sign `-`: `X = 3*Y+2`, a contraction.

Put `X+1 = 2^e*m` with `m` odd. After `e` odd steps `X` stands at the even value `3^e*m-1`,
and the two heads meet `e+2` steps after alignment exactly on the lifts with
`3^e*m ≡ 3 (mod 4)` for `+` and `3^e*m ≡ 1 (mod 4)` for `-`.

`original` turns one chart, its original registration, both strict prices and both signed
head equations into the original comparison `Q` at the same buyer, on every lift the two
signs admit. `Crest.of_progression` names such lifts: whole classes modulo `2^(e+2)`.
-/
namespace CollatzConjecture.Row314SignedCarryBuyer
open Function
open Row314RegisteredCarryCharts (Chart source donor buyer)
open Row314RegisteredCarryWallet (registrationFits original_price)
open Row314DirectAffineCoupons (Form val cut upper val_cut)
open Row314AffineWordReplay (run)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginalClient (Witness)
set_option autoImplicit false

/-! ### The crest of a head -/

/-- A start `2^e*m-1` takes `e` odd steps and arrives at `3^e*m-1`. -/
theorem odd_run (e m : ℕ) (hm : 0 < m) : shortcutStep^[e] (2^e*m-1) = 3^e*m-1 := by
  induction e generalizing m with
  | zero => simp
  | succ e ih =>
    have pos : 0 < 2^e*m := Nat.mul_pos (Nat.two_pow_pos e) hm
    have double : 2^(e+1)*m = 2*(2^e*m) := by ring
    have triple : 2^e*(3*m) = 3*(2^e*m) := by ring
    have step : shortcutStep (2^(e+1)*m-1) = 2^e*(3*m)-1 := by
      rw [double, triple]
      generalize 2^e*m = q at pos
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
      omega
    have last : 3^e*(3*m) = 3^(e+1)*m := by ring
    rw [iterate_succ_apply, step, ih (3*m) (by omega), last]

/-- An even value `V ≡ 2 (mod 4)` and its expansion `3*V+2` agree two steps later. -/
theorem two_steps {V : ℕ} (hV : V % 4 = 2) :
    shortcutStep^[2] (3*V+2) = shortcutStep^[2] V := by
  have lo : shortcutStep V = V/2 := by
    rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]
  have hi : shortcutStep (3*V+2) = (3*V+2)/2 := by
    rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]
  have lo2 : shortcutStep (V/2) = (3*(V/2)+1)/2 := by
    rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
  have hi2 : shortcutStep ((3*V+2)/2) = (3*V+2)/2/2 := by
    rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]
  show shortcutStep (shortcutStep (3*V+2)) = shortcutStep (shortcutStep V)
  rw [lo, hi, lo2, hi2]
  omega

private theorem iter_two (e x : ℕ) :
    shortcutStep^[e+2] x = shortcutStep^[2] (shortcutStep^[e] x) := by
  rw [Nat.add_comm e 2, iterate_add_apply]

/-- Sign `+`. With `X+1 = 2^e*m` and `3^e*m ≡ 3 (mod 4)`, the expansion `3*X+2` meets `X`
after `e+2` steps. -/
theorem expansion_meets {X e m : ℕ} (hX : X+1 = 2^e*m) (hc : 3^e*m % 4 = 3) :
    shortcutStep^[e+2] (3*X+2) = shortcutStep^[e+2] X := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hc
    · exact h
  have top : 0 < 3^e*m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  have x1 : X = 2^e*m-1 := by omega
  have x3 : 3*X+2 = 2^e*(3*m)-1 := by
    have triple : 2^e*(3*m) = 3*(2^e*m) := by ring
    omega
  have a : shortcutStep^[e] X = 3^e*m-1 := by rw [x1]; exact odd_run e m hm
  have b : shortcutStep^[e] (3*X+2) = 3*(3^e*m-1)+2 := by
    rw [x3, odd_run e (3*m) (by omega)]
    have triple : 3^e*(3*m) = 3*(3^e*m) := by ring
    omega
  rw [iter_two e (3*X+2), iter_two e X, a, b]
  exact two_steps (by omega)

/-- Sign `-`. With `X = 3*Y+2`, `X+1 = 2^e*m` and `3^e*m ≡ 1 (mod 4)`, the source head `X`
meets its contraction `Y` after `e+2` steps. -/
theorem contraction_meets {X Y e m : ℕ} (hXY : X = 3*Y+2) (hX : X+1 = 2^e*m)
    (hc : 3^e*m % 4 = 1) : shortcutStep^[e+2] X = shortcutStep^[e+2] Y := by
  have three : 3 ∣ 2^e*m := ⟨Y+1, by omega⟩
  have coprime : Nat.Coprime 3 (2^e) := (by decide : Nat.Coprime 3 2).pow_right e
  obtain ⟨n, rfl⟩ := coprime.dvd_of_dvd_mul_left three
  have hY : Y+1 = 2^e*n := by
    have triple : 2^e*(3*n) = 3*(2^e*n) := by ring
    omega
  have hn : 3^e*n % 4 = 3 := by
    have triple : 3^e*(3*n) = 3*(3^e*n) := by ring
    omega
  rw [hXY]
  exact expansion_meets hY hn

/-- `Crest X c`: with `X+1 = 2^e*m` and `m` odd, so that `e = v₂(X+1)` and `m` is the odd
part of `X+1`, the number `3^e*m` is `c` modulo 4. -/
def Crest (X c : ℕ) : Prop := ∃ e m : ℕ, X+1 = 2^e*m ∧ m % 2 = 1 ∧ 3^e*m % 4 = c

/-- The crest class is constant on a class of lifts modulo `2^(e+2)`: if the affine head
`x+y*k` has `x+y*k₀+1 = 2^e*m` with `m` odd, every lift `k₀+2^(e+2)*u` has the crest of `k₀`. -/
theorem Crest.of_progression {x y k₀ e m c : ℕ} (h : x+y*k₀+1 = 2^e*m) (odd : m % 2 = 1)
    (hc : 3^e*m % 4 = c) (u : ℕ) : Crest (x+y*(k₀+2^(e+2)*u)) c := by
  refine ⟨e, m+4*(y*u), ?_, by omega, ?_⟩
  · calc x+y*(k₀+2^(e+2)*u)+1 = (x+y*k₀+1)+2^e*(4*(y*u)) := by ring
      _ = 2^e*m+2^e*(4*(y*u)) := by rw [h]
      _ = 2^e*(m+4*(y*u)) := by ring
  · have spread : 3^e*(m+4*(y*u)) = 3^e*m+4*(3^e*(y*u)) := by ring
    omega

/-! ### Signs -/

/-- The sign `z ∈ {-1, 0, +1}` of one arm. -/
inductive Sign where
  | minus
  | zero
  | plus
  deriving DecidableEq

/-- The integer a sign stands for. -/
def Sign.toInt : Sign → ℤ
  | .minus => -1
  | .zero => 0
  | .plus => 1

/-- The lifts a sign admits, read at the source head `X` of its arm: all of them for `0`,
crest `3 (mod 4)` for `+`, crest `1 (mod 4)` for `-`. -/
def Sign.Admits : Sign → ℕ → Prop
  | .minus, X => Crest X 1
  | .zero, _ => True
  | .plus, X => Crest X 3

/-- The signed equation between a source head `x` and a donor head `y`, both affine. -/
def headFits : Sign → ℕ × ℕ → ℕ × ℕ → Bool
  | .minus, x, y => x == (3*y.1+2, 3*y.2)
  | .zero, x, y => x == y
  | .plus, x, y => y == (3*x.1+2, 3*x.2)

/-- Both affine words replay, to clocks `hs` and `hd`, and the heads satisfy the signed
equation. -/
def signedAgree (z : Sign) (hs hd : ℕ) (s d : Form) : Bool :=
  match run hs s.1 s.2, run hd d.1 d.2 with
  | some x, some y => headFits z x y
  | _, _ => false

/-- A signed head equation gives the meeting on every admitted lift: at the heads for sign
`0`, and `e+2` steps after the heads otherwise. -/
theorem meet_of_signedAgree {z : Sign} {hs hd : ℕ} {s d : Form}
    (v : signedAgree z hs hd s d = true) (k : ℕ)
    (admitted : z.Admits (shortcutStep^[hs] (val s k))) : Meets (val s k) (val d k) := by
  cases rs : run hs s.1 s.2 with
  | none => simp [signedAgree, rs] at v
  | some x =>
    cases rd : run hd d.1 d.2 with
    | none => simp [signedAgree, rs, rd] at v
    | some y =>
      have hx : shortcutStep^[hs] (val s k) = x.1+x.2*k :=
        Row314AffineWordReplay.sound hs s.1 s.2 x.1 x.2 rs k
      have hy : shortcutStep^[hd] (val d k) = y.1+y.2*k :=
        Row314AffineWordReplay.sound hd d.1 d.2 y.1 y.2 rd k
      have fits : headFits z x y = true := by simpa [signedAgree, rs, rd] using v
      rw [hx] at admitted
      cases z with
      | zero =>
        have same : x = y := by simpa [headFits] using fits
        exact ⟨hs, hd, by rw [hx, hy, same]⟩
      | plus =>
        have grown : y = (3*x.1+2, 3*x.2) := by simpa [headFits] using fits
        have crest : Crest (x.1+x.2*k) 3 := admitted
        obtain ⟨e, m, hX, -, hc⟩ := crest
        have head : y.1+y.2*k = 3*(x.1+x.2*k)+2 := by rw [grown]; ring
        refine ⟨e+2+hs, e+2+hd, ?_⟩
        rw [iterate_add_apply shortcutStep (e+2) hs, iterate_add_apply shortcutStep (e+2) hd,
          hx, hy, head]
        exact (expansion_meets hX hc).symm
      | minus =>
        have shrunk : x = (3*y.1+2, 3*y.2) := by simpa [headFits] using fits
        have crest : Crest (x.1+x.2*k) 1 := admitted
        obtain ⟨e, m, hX, -, hc⟩ := crest
        have head : x.1+x.2*k = 3*(y.1+y.2*k)+2 := by rw [shrunk]; ring
        refine ⟨e+2+hs, e+2+hd, ?_⟩
        rw [iterate_add_apply shortcutStep (e+2) hs, iterate_add_apply shortcutStep (e+2) hd,
          hx, hy]
        exact contraction_meets head hX hc

/-! ### One signed chart -/

/-- The source progression of a chart as an affine form in the lift. -/
abbrev sourceForm (c : Chart) : Form := cut source c.residue c.modulus

theorem val_upper (a : Form) (pos : 0 < a.1) (k : ℕ) : val (upper a) k = 9*val a k-1 := by
  show 9*a.1-1+9*a.2*k = 9*(a.1+a.2*k)-1
  have assoc : 9*a.2*k = 9*(a.2*k) := Nat.mul_assoc 9 a.2 k
  omega

theorem sourceForm_val (c : Chart) (k : ℕ) :
    val (sourceForm c) k = val source (c.residue+c.modulus*k) :=
  val_cut source c.residue c.modulus k

theorem sourceForm_upper_val (c : Chart) (k : ℕ) :
    val (upper (sourceForm c)) k = 9*val source (c.residue+c.modulus*k)-1 := by
  have pos : 0 < (sourceForm c).1 := by
    show 0 < 273737926450+990677827584*c.residue
    omega
  rw [val_upper _ pos, sourceForm_val]

/-- The lower source head is affine in the lift. -/
theorem lower_head (c : Chart) {x : ℕ × ℕ}
    (replay : run 24 (sourceForm c).1 (sourceForm c).2 = some x) (k : ℕ) :
    shortcutStep^[24] (val source (c.residue+c.modulus*k)) = x.1+x.2*k := by
  rw [← sourceForm_val]
  exact Row314AffineWordReplay.sound 24 _ _ x.1 x.2 replay k

/-- The upper source head is affine in the lift. -/
theorem upper_head (c : Chart) {x : ℕ × ℕ}
    (replay : run 24 (upper (sourceForm c)).1 (upper (sourceForm c)).2 = some x) (k : ℕ) :
    shortcutStep^[24] (9*val source (c.residue+c.modulus*k)-1) = x.1+x.2*k := by
  rw [← sourceForm_upper_val]
  exact Row314AffineWordReplay.sound 24 _ _ x.1 x.2 replay k

/-- The finite check of one signed chart: its original Carry registration, both strict price
inequalities at the original fee `2^30`, and the two signed head equations at clocks `24` and
`c.donorClock`, in straight or crossed order. `lo` and `hi` are the signs of the lower and the
upper source arm. -/
def check (c : Chart) (lo hi : Sign) : Bool :=
  registrationFits c.foot c.used c.index c.unitIndex &&
  decide (2^30*(donor c).1 < 2^65*(sourceForm c).1 ∧
    2^30*(donor c).2 < 2^65*(sourceForm c).2) &&
  (if c.crossed then
    signedAgree lo 24 c.donorClock (sourceForm c) (upper (donor c)) &&
    signedAgree hi 24 c.donorClock (upper (sourceForm c)) (donor c)
  else
    signedAgree lo 24 c.donorClock (sourceForm c) (donor c) &&
    signedAgree hi 24 c.donorClock (upper (sourceForm c)) (upper (donor c)))

/-- A registered donor is positive and one modulo nine on every lift. -/
theorem donor_unit (c : Chart)
    (registered : registrationFits c.foot c.used c.index c.unitIndex = true) (k : ℕ) :
    0 < val (donor c) k ∧ val (donor c) k % 9 = 1 ∧ 0 < (donor c).1 := by
  obtain ⟨-, -, -, phase', stride'⟩ := of_decide_eq_true registered
  have phase : (donor c).1 % 576 = 82 := phase'
  have stride : (donor c).2 % 576 = 0 := stride'
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero stride
  have spread : val (donor c) k = (donor c).1+576*(q*k) := by
    show (donor c).1+(donor c).2*k = (donor c).1+576*(q*k)
    rw [hq, Nat.mul_assoc]
  rw [spread]
  generalize (donor c).1 = d₁ at phase ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The literal original witness: the donor of a signed chart, with its original stock below
the source's and both physical meetings, on every lift the two signs admit. -/
theorem witness (c : Chart) (lo hi : Sign) (ok : check c lo hi = true) (k : ℕ)
    (low : lo.Admits (shortcutStep^[24] (val source (c.residue+c.modulus*k))))
    (high : hi.Admits (shortcutStep^[24] (9*val source (c.residue+c.modulus*k)-1))) :
    Witness (val source (c.residue+c.modulus*k)) := by
  unfold check at ok
  obtain ⟨front, heads⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨registered, numbers⟩ := Bool.and_eq_true_iff.mp front
  obtain ⟨constant, slope⟩ := of_decide_eq_true numbers
  obtain ⟨positive, unit, first⟩ := donor_unit c registered k
  have source_at := sourceForm_val c k
  have upper_source := sourceForm_upper_val c k
  have upper_donor := val_upper (donor c) first k
  have cheaper : 2^30*val (donor c) k < 2^65*val source (c.residue+c.modulus*k) := by
    rw [← source_at]
    have slopes := Nat.mul_le_mul_right k slope.le
    have left : 2^30*val (donor c) k = 2^30*(donor c).1+2^30*(donor c).2*k := by
      show 2^30*((donor c).1+(donor c).2*k) = _
      ring
    have right : 2^65*val (sourceForm c) k =
        2^65*(sourceForm c).1+2^65*(sourceForm c).2*k := by
      show 2^65*((sourceForm c).1+(sourceForm c).2*k) = _
      ring
    rw [left, right]
    exact Nat.add_lt_add_of_lt_of_le constant slopes
  have price := original_price c.foot c.used c.index c.unitIndex registered k
  refine ⟨val (donor c) k, positive, unit, lt_of_le_of_lt (le_of_eq price) cheaper, ?_⟩
  split at heads
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k (by rw [source_at]; exact low)
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at, upper_donor] at m₁
    rw [upper_source] at m₂
    exact Or.inr ⟨m₁, m₂⟩
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k (by rw [source_at]; exact low)
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at] at m₁
    rw [upper_source, upper_donor] at m₂
    exact Or.inl ⟨m₁, m₂⟩

/-- The reusable signed Carry buyer. One checked chart gives the original comparison `Q` at
the buyer of every lift its two signs admit, from shortcut invariance and the buyer's own
original `Below`. -/
theorem original (c : Chart) (lo hi : Sign) (ok : check c lo hi = true) (k : ℕ)
    (low : lo.Admits (shortcutStep^[24] (val source (c.residue+c.modulus*k))))
    (high : hi.Admits (shortcutStep^[24] (9*val source (c.residue+c.modulus*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (c.residue+c.modulus*k))) :
    ThreeLowPairRank.Q P (buyer (c.residue+c.modulus*k)) := by
  apply Row314RunOneSourceOriginalClient.consume
    (321148848+1162261467*(c.residue+c.modulus*k)) _ inv prior
  intro h v addr param
  have ev : v=c.residue+c.modulus*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) (witness c lo hi ok k low high)

#print axioms expansion_meets
#print axioms contraction_meets
#print axioms Crest.of_progression
#print axioms meet_of_signedAgree
#print axioms witness
#print axioms original
end CollatzConjecture.Row314SignedCarryBuyer
