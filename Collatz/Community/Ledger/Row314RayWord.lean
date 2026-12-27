import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.DirectFortyReceipts

/-! Ray 40 returns from @kelvinleung's branching question and @tcejvan19's
n-19e81c8914. Every branch uses the same two physical arms. -/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace CollatzConjecture.Row314Word
inductive Letter where
  | F | G
  deriving DecidableEq
open Letter
def ticks : Letter → ℕ | F => 5 | G => 6
def base : Letter → ℕ | F => 3 | G => 6
def gain : Letter → ℕ | F => 3 | G => 7
def clock : List Letter → ℕ | [] => 0 | a::w => ticks a + clock w
def factor : List Letter → ℕ | [] => 1 | a::w => gain a * factor w
inductive Runs : List Letter → ℕ → ℕ → Prop
  | nil (x : ℕ) : Runs [] x x
  | cons {w : List Letter} {a : Letter} {u d : ℕ}
      (rest : Runs w (1+9*u) d) : Runs (a::w) (base a + 2^ticks a*u) d
end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Function
open private run from Collatz.Community.Ledger.DirectFortyReceipts

theorem F_arms (u : ℕ) :
    shortcutStep^[5] (3 + 32*u) = 1 + 9*u ∧
      shortcutStep^[5] (9*(3 + 32*u)-1) = 9*(1 + 9*u)-1 :=
  run ⟨3, 32⟩ ⟨1, 9⟩ 5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) u

theorem G_arms (u : ℕ) :
    shortcutStep^[6] (6 + 64*u) = 1 + 9*u ∧
      shortcutStep^[6] (9*(6 + 64*u)-1) = 9*(1 + 9*u)-1 :=
  run ⟨6, 64⟩ ⟨1, 9⟩ 6 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) u

theorem letter_arms (a : Letter) (u : ℕ) :
    shortcutStep^[ticks a] (base a + 2^ticks a*u) = 1 + 9*u ∧
      shortcutStep^[ticks a] (9*(base a + 2^ticks a*u)-1) = 9*(1 + 9*u)-1 := by
  cases a with
  | F => exact F_arms u
  | G => exact G_arms u

theorem arms {w x d} (r : Runs w x d) :
    shortcutStep^[clock w] x = d ∧ shortcutStep^[clock w] (9*x-1) = 9*d-1 := by
  induction r with
  | nil x => simp [clock]
  | @cons w a u d rest ih =>
    obtain ⟨lo, hi⟩ := letter_arms a u
    constructor
    · simpa only [clock, Nat.add_comm (ticks a) (clock w), Function.iterate_add_apply, lo] using ih.1
    · simpa only [clock, Nat.add_comm (ticks a) (clock w), Function.iterate_add_apply, hi] using ih.2

theorem runs_append (p q : List Letter) (x d : ℕ) :
    Runs (p ++ q) x d ↔ ∃ y, Runs p x y ∧ Runs q y d := by
  induction p generalizing x d with
  | nil =>
    constructor
    · exact fun hit => ⟨x, .nil x, hit⟩
    · rintro ⟨y, first, last⟩
      cases first
      exact last
  | cons a p ih =>
    constructor
    · intro hit
      cases hit with
      | cons rest =>
        obtain ⟨y, first, last⟩ := (ih _ _).mp rest
        exact ⟨y, .cons first, last⟩
    · rintro ⟨y, first, last⟩
      cases first with
      | cons rest => exact .cons ((ih _ _).mpr ⟨y, rest, last⟩)

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Letter

private theorem next_gain (a : Letter) (u : ℕ)
    (unit : (base a + 2^ticks a*u) % 9 = 1) :
    gain a * (1+9*u) ≤ base a + 2^ticks a*u := by
  cases a
  · change 3*(1+9*u) ≤ 3+32*u
    omega
  · change (6+64*u) % 9 = 1 at unit
    change 7*(1+9*u) ≤ 6+64*u
    have nonzero : 0 < u := by omega
    omega

theorem bounds {w x d} (r : Runs w x d) (pos : 0 < x) (unit : x % 9 = 1) :
    0 < d ∧ d % 9 = 1 ∧ factor w * d ≤ x := by
  induction r with
  | nil x => exact ⟨pos, unit, by simp [factor]⟩
  | @cons w a u d rest ih =>
    obtain ⟨dp, du, bound⟩ := ih (by omega) (by omega)
    refine ⟨dp, du, ?_⟩
    simp only [factor, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (gain a) bound) (next_gain a u unit)

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

open Letter

/-- Every nonempty return word ends at a positive number in the unit class. -/
theorem end_unit {w : List Letter} {x d : ℕ} (path : Runs w x d)
    (input : 0 < x ∧ x % 9 = 1) : 0 < d ∧ d % 9 = 1 := by
  induction path with
  | nil => exact input
  | cons rest ih => exact ih ⟨by omega, by omega⟩

private theorem g_cons {w : List Letter} {x d : ℕ} (path : Runs (G::w) x d) :
    ∃ u, x=6+64*u ∧ Runs w (1+9*u) d := by
  cases path with
  | cons rest => exact ⟨_, rfl, rest⟩

private theorem ggg_reverse {x d : ℕ} (path : Runs [G,G,G] x d) :
    262144*d = 729*x+47530 := by
  obtain ⟨u, left, p⟩ := g_cons path
  obtain ⟨v, middle, q⟩ := g_cons p
  obtain ⟨w, right, r⟩ := g_cons q
  cases r
  omega

/-- The unit phase at the start of the last three Gs contributes the last
    factor of nine in the output modulus. -/
theorem ggg_ternary {w : List Letter} {x d : ℕ} (path : Runs (w ++ [G,G,G]) x d)
    (input : x%9=1) : d%6561=2386 := by
  induction w generalizing x d with
  | nil =>
    have rev := ggg_reverse path
    omega
  | cons a w ih =>
    cases path with
    | cons rest => exact ih rest (by omega)

/-- Exact own-one address of the inexpensive terminal. -/
theorem ggg_own_one {w : List Letter} {x d : ℕ} (path : Runs (w ++ [G,G,G]) x d)
    (input : x%9=1) (dyadic : d%64=18) :
    d%419904=2386 ∧ d%576=82 ∧ ((d%419904)-82)/576=4 := by
  have ternary := ggg_ternary path input
  have address : d%419904 = 2386 := by omega
  exact ⟨address, by omega, by rw [address]⟩

/-- The alternate terminal is in the protected companion-three class. -/
theorem companion_three_phase {d : ℕ} (unit : d%9=1) (dyadic : d%256=242) :
    d%2304=1522 ∧ d=82+288*((d-82)/288) ∧ ((d-82)/288)%8=5 := by
  have address : d%2304=1522 := by omega
  exact ⟨address, by omega, by omega⟩

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

private theorem affine_residue (A S B k : ℕ) (odd : Odd S) :
    ∃ r : ℕ, r < 2^k ∧ ∀ v : ℕ, (A+S*v) % 2^k = B % 2^k ↔ v % 2^k = r := by
  let m : ℕ := 2^k
  have mPos : 0 < m := pow_pos (by decide) _
  have cop : m.Coprime S := (Nat.coprime_two_left.mpr odd).pow_left k
  have same (v t : ℕ) : (A+S*v) % m = (A+S*t) % m ↔ v % m = t % m := by
    change (A+S*v ≡ A+S*t [MOD m]) ↔ (v ≡ t [MOD m])
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime cop (h.add_left_cancel' A),
      fun h => (h.mul_left S).add_left A⟩
  let f : Fin m → Fin m := fun t => ⟨(A+S*t.val) % m, Nat.mod_lt _ mPos⟩
  have inj : Function.Injective f := by
    intro v t eq
    have eq' := (same v.val t.val).mp (congrArg Fin.val eq)
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt t.isLt] using eq')
  obtain ⟨r, eqr⟩ := Finite.surjective_of_injective inj ⟨B % m, Nat.mod_lt _ mPos⟩
  have found : (A+S*r.val) % m = B % m := congrArg Fin.val eqr
  refine ⟨r.val,r.isLt,fun v => ?_⟩
  change (A+S*v) % m = B % m ↔ v % m = r.val
  rw [← found, same, Nat.mod_eq_of_lt r.isLt]

private theorem head_cylinder (a : Letter) (A S : ℕ) (odd : Odd S) :
    ∃ r q : ℕ, r < 2^ticks a ∧ ∀ v t : ℕ,
      A+S*v = base a+2^ticks a*t ↔ ∃ u, v = r+2^ticks a*u ∧ t = q+S*u := by
  let m : ℕ := 2^ticks a
  have mPos : 0 < m := pow_pos (by decide) _
  have baseSmall : base a < m := by cases a <;> decide
  obtain ⟨r, rLt, residue⟩ := affine_residue A S (base a) (ticks a) odd
  have start : (A+S*r) % m = base a := by
    have hr : (A+S*r) % m = base a % m := (residue r).mpr (Nat.mod_eq_of_lt rLt)
    rwa [Nat.mod_eq_of_lt baseSmall] at hr
  let q := (A+S*r)/m
  have first : A+S*r = base a+m*q := by
    simpa only [start,q] using (Nat.mod_add_div (A+S*r) m).symm
  have line (u : ℕ) : A+S*(r+m*u) = base a+m*(q+S*u) := by
    calc
      _ = (A+S*r)+m*(S*u) := by ring
      _ = _ := by rw [first]; ring
  refine ⟨r,q,rLt,?_⟩
  intro v t
  change A+S*v = base a+m*t ↔ ∃ u, v = r+m*u ∧ t = q+S*u
  constructor
  · intro eq
    have vr : v % m = r := (residue v).mp (by rw [eq, Nat.add_mul_mod_self_left])
    have decompose : v = r+m*(v/m) := by
      simpa only [vr] using (Nat.mod_add_div v m).symm
    refine ⟨v/m,decompose,?_⟩
    have eq' : base a+m*(q+S*(v/m)) = base a+m*t :=
      (line (v/m)).symm.trans ((congrArg (fun x => A+S*x) decompose).symm.trans eq)
    exact (Nat.eq_of_mul_eq_mul_left mPos (Nat.add_left_cancel eq')).symm
  · rintro ⟨u,rfl,rfl⟩
    exact line u

private theorem runs_cons_iff {a : Letter} {w : List Letter} {x y : ℕ} :
    Runs (a::w) x y ↔ ∃ t, x = base a+2^ticks a*t ∧ Runs w (1+9*t) y := by
  constructor
  · intro run
    cases run with
    | @cons _ _ t _ rest => exact ⟨t,rfl,rest⟩
  · rintro ⟨t,rfl,rest⟩
    exact .cons rest

/-- A word consumes a single residue class of the affine input parameter,
and its outputs form a ray with slope multiplied by nine per letter. -/
theorem runs_cylinder (w : List Letter) (A S : ℕ) (odd : Odd S) :
    ∃ r d, r < 2^clock w ∧ ∀ v y,
      Runs w (A+S*v) y ↔ ∃ u, v = r+2^clock w*u ∧ y = d+S*9^w.length*u := by
  induction w generalizing A S with
  | nil =>
    refine ⟨0,A,by decide,?_⟩
    intro v y
    constructor
    · intro run
      cases run
      exact ⟨v,by simp [clock],by simp⟩
    · rintro ⟨u,hv,hy⟩
      have same : v = u := by simpa [clock] using hv
      have out : y = A+S*u := by simpa using hy
      rw [same,out]
      exact .nil _
  | cons a w ih =>
    obtain ⟨r₀,q,hr₀,head⟩ := head_cylinder a A S odd
    obtain ⟨r₁,d,hr₁,tail⟩ := ih (1+9*q) (9*S) ((by decide : Odd (9 : ℕ)).mul odd)
    refine ⟨r₀+2^ticks a*r₁,d,?_,?_⟩
    · rw [clock, Nat.pow_add]
      calc
        _ < 2^ticks a*(r₁+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hr₁
    · intro v y
      rw [runs_cons_iff]
      constructor
      · rintro ⟨t,ht,rest⟩
        obtain ⟨j,hv,htEq⟩ := (head v t).mp ht
        have align : 1+9*t = (1+9*q)+(9*S)*j := by rw [htEq]; ring
        have tailRun : Runs w ((1+9*q)+(9*S)*j) y := align ▸ rest
        obtain ⟨u,hj,hy⟩ := (tail j y).mp tailRun
        refine ⟨u,?_,?_⟩
        · rw [hv,hj,clock,Nat.pow_add]
          ring
        · rw [hy,List.length_cons,Nat.pow_succ]
          ring
      · rintro ⟨u,hv,hy⟩
        let j := r₁+2^clock w*u
        refine ⟨q+S*j,(head v _).mpr ⟨j,?_,rfl⟩,?_⟩
        · rw [hv,clock,Nat.pow_add]
          unfold j
          ring
        · have tailRun : Runs w ((1+9*q)+(9*S)*j) y :=
            (tail j y).mpr ⟨u,rfl,by rw [hy,List.length_cons,Nat.pow_succ]; ring⟩
          have align : 1+9*(q+S*j) = (1+9*q)+(9*S)*j := by ring
          rw [align]
          exact tailRun

end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word

/-- A terminal residue condition costs exactly k extra input bits. Earlier
letters do not weaken the condition because the final slope is still odd. -/
theorem refined_cylinder (w : List Letter) (A S b k : ℕ) (odd : Odd S) :
    ∃ r, r < 2^(clock w + k) ∧ ∀ v,
      (∃ y, Runs w (A+S*v) y ∧ y%2^k=b%2^k) ↔
        ∃ u, v = r + 2^(clock w+k)*u := by
  obtain ⟨a,d,ha,run⟩ := runs_cylinder w A S odd
  obtain ⟨c,hc,phase⟩ := affine_residue d (S*9^w.length) b k
    (odd.mul ((show Odd (9:ℕ) from ⟨4,rfl⟩).pow))
  refine ⟨a+2^clock w*c,?_,?_⟩
  · rw [Nat.pow_add]
    have cap := Nat.mul_le_mul_left (2^clock w) hc
    rw [Nat.mul_succ] at cap
    omega
  · intro v
    constructor
    · rintro ⟨y,h,eq⟩
      obtain ⟨j,hv,rfl⟩ := (run _ _).mp h
      have rem := (phase j).mp eq
      have dec := Nat.mod_add_div j (2^k)
      rw [rem] at dec
      refine ⟨j/2^k,?_⟩
      calc
        v = a+2^clock w*(c+2^k*(j/2^k)) := by rw [dec,hv]
        _ = _ := by rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · rintro ⟨u,hv⟩
      refine ⟨_,(run _ _).mpr ⟨c+2^k*u,?_,rfl⟩,(phase _).mpr ?_⟩
      · rw [hv,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

#print axioms runs_cylinder
#print axioms refined_cylinder
#print axioms arms
end CollatzConjecture.Row314Word

namespace CollatzConjecture.Row314Word.Witness

open Letter

private theorem affine {w : List Letter} {x d : ℕ} (run : Runs w x d) (q : ℕ) :
    Runs w (x + 2^clock w*q) (d + 9^w.length*q) := by
  induction run generalizing q with
  | nil x => exact Runs.nil _
  | @cons w a v d prior ih =>
    have start : base a + 2^ticks a*v + 2^clock (a::w)*q =
        base a + 2^ticks a*(v + 2^clock w*q) := by
      simp [clock, Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have next : 1+9*v + 2^clock w*(9*q) = 1+9*(v+2^clock w*q) := by
      simp [Nat.mul_add, Nat.add_assoc, Nat.mul_left_comm]
    have last : d + 9^w.length*(9*q) = d + 9^(a::w).length*q := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [start]
    apply Runs.cons (a := a) (u := v + 2^clock w*q)
    simpa only [next, last] using ih (9*q)

def helper (v : ℕ) : ℕ := 8938342108+31381059609*v

/-- A progression with 31 consecutive G returns and terminal residue 18 modulo 64. -/
def g31Param (u : ℕ) : ℕ := 5385946721705933211728082569966653599597056923183561820410 + 2^(6*31+6)*u

def g31Terminal (u : ℕ) : ℕ := 657458365890865486505863047048996070461778+766240971683969266470575361709891014763584*u

private theorem g31_seed :
    Runs (List.replicate 31 G) 169016715124752024286211777027397469751209661687389487535231701161798 657458365890865486505863047048996070461778 := by
  apply Runs.cons (a := G) (u := 2640886173824250379472059016053085464862650963865460742737995330653)
  apply Runs.cons (a := G) (u := 371374618194035209613258299132465143496310291793580416947530593373)
  apply Runs.cons (a := G) (u := 52224555683536201351864448315502910804168634783472246133246489693)
  apply Runs.cons (a := G) (u := 7344078142997278315105938044367596831836214266425784612487787613)
  apply Runs.cons (a := G) (u := 1032760988858992263061772537489193304476967631216125961131095133)
  apply Runs.cons (a := G) (u := 145232014058295786993061763084417808442073573139767713284060253)
  apply Runs.cons (a := G) (u := 20423251976947845045899310433746254312166596222779834680570973)
  apply Runs.cons (a := G) (u := 2872019809258290709579590529745567012648427593828414251955293)
  apply Runs.cons (a := G) (u := 403877785676947131034629918245470361153685130382120754181213)
  apply Runs.cons (a := G) (u := 56795313610820690301744832253269269537236971459985731056733)
  apply Runs.cons (a := G) (u := 7986840976521659573682867035615991028673949111560493429853)
  apply Runs.cons (a := G) (u := 1123149512323358377549153176883498738407274093813194388573)
  apply Runs.cons (a := G) (u := 157942900170472271842849665499242010088522919442480460893)
  apply Runs.cons (a := G) (u := 22210720336472663227900734210830907668698535546598814813)
  apply Runs.cons (a := G) (u := 3123382547316468266423540748398096390910731561240458333)
  apply Runs.cons (a := G) (u := 439225670716378349965810417743482304971821625799439453)
  apply Runs.cons (a := G) (u := 61766109944490705463942089995177199136662416128046173)
  apply Runs.cons (a := G) (u := 8685859210944005455866856405571793628593152268006493)
  apply Runs.cons (a := G) (u := 1221448951539000767231276682033533479020912037688413)
  apply Runs.cons (a := G) (u := 171766258810171982891898283410965645487315755299933)
  apply Runs.cons (a := G) (u := 24154630145180435094173196104667043896653778089053)
  apply Runs.cons (a := G) (u := 3396744864165998685118105702218803047966937543773)
  apply Runs.cons (a := G) (u := 477667246523343565094733614374519178620350592093)
  apply Runs.cons (a := G) (u := 67171956542345188841446914521416759493486802013)
  apply Runs.cons (a := G) (u := 9446056388767292180828472354574231803771581533)
  apply Runs.cons (a := G) (u := 1328351679670400462929003924862001347405378653)
  apply Runs.cons (a := G) (u := 186799454953650065099391176933718939478881373)
  apply Runs.cons (a := G) (u := 26268673352857040404601884256304225864217693)
  apply Runs.cons (a := G) (u := 3694032190245521306897139973542781762155613)
  apply Runs.cons (a := G) (u := 519473276753276433782410308779453685303133)
  apply Runs.cons (a := G) (u := 73050929543429498500651449672110674495753)
  exact Runs.nil _

theorem g31_run (u : ℕ) :
    Runs (List.replicate 31 G) (helper (g31Param u)) (g31Terminal u) := by
  have lifted := affine g31_seed (2008387814976*u)
  simp only [← Nat.mul_assoc] at lifted
  have input : helper (g31Param u) = 169016715124752024286211777027397469751209661687389487535231701161798+196982103729926773714584559377251507789495413648031556105822655217664*u := by
    unfold helper g31Param
    change 8938342108+31381059609*(5385946721705933211728082569966653599597056923183561820410+6277101735386680763835789423207666416102355444464034512896*u) = _
    omega
  rw [input]
  exact lifted

theorem g31_terminal_phase (u : ℕ) : g31Terminal u % 64 = 18 := by
  unfold g31Terminal
  rw [show (766240971683969266470575361709891014763584 : ℕ) = 64*11972515182562019788602740026717047105681 from by decide +kernel,
    Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem g31_positive (u : ℕ) : 0 < g31Param u := by
  unfold g31Param
  exact Nat.lt_of_lt_of_le (by decide : 0 < 5385946721705933211728082569966653599597056923183561820410)
    (Nat.le_add_right _ _)

theorem ff_run (u : ℕ) :
    Runs [F, F] (helper (895+1024*u)) (2222357345767+2541865828329*u) := by
  have center := Runs.cons (a := F) (u := 877968334130)
    (Runs.cons (a := F) (u := 246928593974) (Runs.nil 2222357345767))
  have lifted := affine center (31381059609*u)
  simp only [← Nat.mul_assoc] at lifted
  have input : helper (895+1024*u) = 28094986692163+32134205039616*u := by
    unfold helper
    omega
  rw [input]
  exact lifted

theorem fg_run (u : ℕ) :
    Runs [F, G] (helper (2015+2048*u)) (2501261547751+2541865828329*u) := by
  have center := Runs.cons (a := F) (u := 1976305420445)
    (Runs.cons (a := G) (u := 277917949750) (Runs.nil 2501261547751))
  have lifted := affine center (31381059609*u)
  simp only [← Nat.mul_assoc] at lifted
  have input : helper (2015+2048*u) = 63241773454243+64268410079232*u := by
    unfold helper
    omega
  rw [input]
  exact lifted

#print axioms g31_run
#print axioms g31_terminal_phase
#print axioms ff_run
#print axioms fg_run

end CollatzConjecture.Row314Word.Witness
