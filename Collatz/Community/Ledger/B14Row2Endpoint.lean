import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314SixColorWidth

/-! The B14 Shield progression at the original rank. No hypothesis on a progress
parameter, no extra spend. The price split uses the catalogue of the actual book. -/
namespace CollatzConjecture.B14Row2Endpoint

open Row314CostedPointed (K)
open Row314CriticalOriginal (old)
open private Discounted Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192


structure Form where
  a : Nat
  s : Nat
  deriving DecidableEq

def value (f : Form) (t : Nat) : Nat := f.a + f.s*t

def upper (f : Form) : Form := ⟨9*f.a-1,9*f.s⟩

def shortcut (n : Nat) : Nat := if n % 2 = 0 then n/2 else (3*n+1)/2

def update (f : Form) : Form :=
  if f.a % 2 = 0 then ⟨f.a/2,f.s/2⟩ else ⟨(3*f.a+1)/2,3*f.s/2⟩

theorem shortcut_value (f : Form) (t : Nat) (ok : f.s % 2 = 0) :
    shortcut (value f t) = value (update f) t := by
  rcases f with ⟨a,s⟩
  change s % 2 = 0 at ok
  have eqs : s = 2*(s/2) := by omega
  have hm : s*t = 2*((s/2)*t) := by
    calc
      s*t = (2*(s/2))*t := congrArg (fun x => x*t) eqs
      _ = 2*((s/2)*t) := Nat.mul_assoc _ _ _
  have hb : (a+s*t)%2=a%2 := by rw [hm]; omega
  change (if (a+s*t)%2=0 then (a+s*t)/2 else (3*(a+s*t)+1)/2) =
    value (if a%2=0 then ⟨a/2,s/2⟩ else ⟨(3*a+1)/2,3*s/2⟩) t
  rw [hb]
  by_cases h : a%2=0
  · simp only [ite_eq_left h, value]
    rw [hm]
    omega
  · simp only [ite_eq_right h, value]
    have h3 : 3*s/2=3*(s/2) := by omega
    rw [hm,h3,Nat.mul_assoc]
    omega

def run : Nat → Form → Form
  | 0, f => f
  | k+1, f => run k (update f)

def legal : Nat → Form → Bool
  | 0, _ => true
  | k+1, f => decide (f.s%2=0) && legal k (update f)

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iterate k (shortcut n)

theorem iterate_value (k : Nat) (f : Form) (ok : legal k f = true) (z : Nat) :
    iterate k (value f z) = value (run k f) z := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    change iterate k (shortcut (value f z)) = _
    rw [shortcut_value f z (of_decide_eq_true head)]
    exact ih _ tail

theorem labels {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcut n))
    (k : Nat) (f : Form) (ok : legal k f = true) (z : Nat) :
    P (value f z) ↔ P (value (run k f) z) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have hp := inv (value f z)
    rw [shortcut_value f z (of_decide_eq_true head)] at hp
    exact hp.trans (ih _ tail)

theorem upper_value (f : Form) (h : 0 < f.a) (t : Nat) :
    value (upper f) t = 9*value f t-1 := by
  change 9*f.a-1+(9*f.s)*t=9*(f.a+f.s*t)-1
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

structure Edge where
  form : Form
  lo : Nat
  hi : Nat
  reversed : Bool

def endpoints (e : Edge) : Form × Form :=
  let l := run e.lo e.form
  let h := run e.hi (upper e.form)
  if e.reversed then (h,l) else (l,h)

def Valid (left right : Form) : List Edge → Bool
  | [] => decide (left=right)
  | e::es => decide (0 < e.form.a) && legal e.lo e.form && legal e.hi (upper e.form) &&
      decide (left=(endpoints e).1) && Valid (endpoints e).2 right es

theorem path {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcut n))
    (left right : Form) (es : List Edge) (z : Nat) (valid : Valid left right es = true)
    (paid : ∀ e ∈ es, P (value e.form z) ↔ P (9*value e.form z-1)) :
    P (value left z) ↔ P (value right z) := by
  induction es generalizing left with
  | nil =>
    have h := of_decide_eq_true (show decide (left=right)=true from valid)
    rw [h]
  | cons e es ih =>
    simp only [Valid,Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨pos,lo⟩,hi⟩,atLeft⟩,rest⟩ := valid
    have q := paid e (List.mem_cons_self)
    rw [← upper_value e.form (of_decide_eq_true pos)] at q
    have p := (labels inv e.lo e.form lo z).symm.trans
      (q.trans (labels inv e.hi (upper e.form) hi z))
    have bridge : P (value (endpoints e).1 z) ↔ P (value (endpoints e).2 z) := by
      cases h : e.reversed
      · simpa [endpoints,h] using p
      · simpa [endpoints,h] using p.symm
    rw [of_decide_eq_true atLeft]
    exact bridge.trans (ih _ rest (fun a ha => paid a (List.mem_cons_of_mem _ ha)))

def Below (W : Nat → Nat) (P : Nat → Prop) (b : Nat) :=
  ∀ c, 0 < c → c%9=1 → W c < W b → (P c ↔ P (9*c-1))

def sized (power : Nat) (b : Form) (e : Edge) : Bool :=
  decide (e.form.a < power*b.a ∧ e.form.s ≤ power*b.s ∧
    e.form.a%9=1 ∧ e.form.s%9=0)

structure Entry where
  buyer : Form
  lo : Nat
  hi : Nat
  power : Nat
  edges : List Edge

def certified (r : Entry) : Bool :=
  decide (0 < r.buyer.a) && legal r.lo r.buyer && legal r.hi (upper r.buyer) &&
  Valid (run r.lo r.buyer) (run r.hi (upper r.buyer)) r.edges &&
  r.edges.all (sized r.power r.buyer)

theorem certified_pay {W : Nat → Nat} {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (shortcut n)) (r : Entry) (ok : certified r = true)
    (k z : Nat) (kp : 0 < k)
    (buyer : k*(r.power*value r.buyer z) ≤ W (value r.buyer z))
    (donors : ∀ e ∈ r.edges, W (value e.form z) ≤ k*value e.form z)
    (below : Below W P (value r.buyer z)) : P (value r.buyer z) ↔ P (9*value r.buyer z-1) := by
  simp only [certified, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨pos,l⟩,h⟩,edges⟩,small⟩ := ok
  have a := labels inv r.lo r.buyer l z
  have b := labels inv r.hi (upper r.buyer) h z
  rw [upper_value r.buyer (of_decide_eq_true pos)] at b
  refine a.trans ((path inv _ _ _ z edges ?_).trans b.symm)
  intro e mem
  obtain ⟨a0,s0,unit,div⟩ := of_decide_eq_true (List.all_eq_true.mp small e mem)
  have cp : 0 < value e.form z := by
    have : 0 < e.form.a := by omega
    exact Nat.add_pos_left this _
  have u : value e.form z % 9 = 1 := by
    simp [value,Nat.add_mod,Nat.mul_mod,unit,div]
  apply below _ cp u
  have hslope : e.form.s*z ≤ (r.power*r.buyer.s)*z := Nat.mul_le_mul_right z s0
  have lt : value e.form z < r.power*value r.buyer z := by
    simp only [value,Nat.mul_add,← Nat.mul_assoc]
    omega
  exact Nat.lt_of_le_of_lt (donors e mem)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt kp) buyer)


set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def B : Form := ⟨6393242517794578,10271347716390912⟩
def rebase (a d p s : Nat) : Form := ⟨a+d*p,d*s⟩
def F (a d : Nat) := rebase a d 16424978723185 26388279066624
def G (a d : Nat) := rebase a d 308316093641 495338913792
def H (a d : Nat) := rebase a d 171093528364 274877906944
def table : Entry := ⟨B,31,31,2^30,[
  ⟨F 1579979314 1207959552,70,70,false⟩,
  ⟨G 28728585010 10871635968,50,50,true⟩,
  ⟨G 3677258870578 1391569403904,57,57,false⟩,
  ⟨G 817168637746 309237645312,58,58,true⟩,
  ⟨H 208378077490 82556485632,60,60,true⟩,
  ⟨H 390268223794 154618822656,72,72,true⟩]⟩

theorem receipt : certified table = true := by decide

def addr (t : Nat) := 677452354+1088391168*t
theorem address (t : Nat) :
    82+288*(2*(3235+16384*addr t)) = value B t ∧
    value B t = 5042987794+4897760256*(1305339+2097152*t) ∧
    value B t%576=82 ∧
    1152946+1119744*(1305339+2097152*t) = 12095203762+28991029248*(50+81*t) ∧
    (1152946+1119744*(1305339+2097152*t))%4608=946 := by
  simp only [addr,B,value,Nat.mul_add]
  omega

def origin (x : Nat) := x%1207959552=1579979314%1207959552 ∨
    x%10871635968=28728585010%10871635968 ∨ x%1391569403904=3677258870578%1391569403904 ∨
    x%309237645312=817168637746%309237645312 ∨ x%82556485632=208378077490%82556485632 ∨
    x%154618822656=390268223794%154618822656

def check (e : Edge) : Bool :=
  let a := e.form.a
  let d := e.form.s
  decide (a%2304=2098 ∧ d%(288*32768)=0 ∧ ((a-82)/288)%32768≠20871 ∧
    ((a%1207959552=1579979314%1207959552 ∧ d%1207959552=0) ∨
     (a%10871635968=28728585010%10871635968 ∧ d%10871635968=0) ∨
     (a%1391569403904=3677258870578%1391569403904 ∧ d%1391569403904=0) ∨
     (a%309237645312=817168637746%309237645312 ∧ d%309237645312=0) ∨
     (a%82556485632=208378077490%82556485632 ∧ d%82556485632=0) ∨
     (a%154618822656=390268223794%154618822656 ∧ d%154618822656=0)))

theorem sources (e : Edge) (mem : e ∈ table.edges) (t : Nat) :
    value e.form t%2304=2098 ∧ ((value e.form t-82)/288)%32768≠20871 ∧ origin (value e.form t) := by
  have good : table.edges.all check = true := by decide
  have ok := List.all_eq_true.mp good e mem
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨a,d,h,o⟩ := ok
  have dd : (e.form.s*t)%(288*32768)=0 := by rw [Nat.mul_mod,d]; simp
  refine ⟨by unfold value; omega, by unfold value; omega, ?_⟩
  have lift {n r : Nat} (c : e.form.a%n=r ∧ e.form.s%n=0) : value e.form t%n=r := by
    unfold value
    rw [Nat.add_mod, Nat.mul_mod, c.2, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, c.1]
  unfold origin
  exact o.imp lift (fun z => z.imp lift (fun y => y.imp lift (fun x => x.imp lift (fun w => w.imp lift lift))))

-- Abstract comparison. Both price inputs are proved below at the original weight.
theorem pay {P : Nat → Prop} {W : Nat → Nat} {K : Nat} (kp : 0<K)
    (inv : ∀ n, P n ↔ P (shortcut n)) (t : Nat)
    (buyer : W (value B t) = K*2^30*value B t)
    (tariff : ∀ x : Nat, x%2304=2098 → ((x-82)/288)%32768≠20871 → origin x → W x ≤ K*x)
    (below : Below W P (value B t)) : P (value B t) ↔ P (9*value B t-1) := by
  apply certified_pay inv table receipt K t kp _ _ below
  · change K*(2^30*value B t) ≤ W (value B t)
    rw [buyer,Nat.mul_assoc]
  · intro e he
    obtain ⟨a,h,r⟩ := sources e he t
    exact tariff _ a h r

-- Use only the primitive projection of the actual graph, then eliminate all vias by induction.
private def misses (p : ℕ × ThreeHeightSixGateCertificates.Form) : Bool :=
  let g := Nat.gcd p.2.slope B.s
  decide (p.2.constant % g ≠ B.a % g)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem miss_list : Row314SixColorWidth.catalogue.all misses = true := by
  decide +kernel

private theorem miss_value {j : ℕ} {f : ThreeHeightSixGateCertificates.Form}
    (mem : (j, f) ∈ Row314SixColorWidth.catalogue) (u t : ℕ) :
    ThreeHeightSixGateCertificates.value f u ≠ value B t := by
  let g := Nat.gcd f.slope B.s
  have bad : f.constant % g ≠ B.a % g :=
    of_decide_eq_true (show decide (f.constant % g ≠ B.a % g) = true from
      List.all_eq_true.mp miss_list _ mem)
  have d₁ : g ∣ f.slope := Nat.gcd_dvd_left _ _
  have d₂ : g ∣ B.s := Nat.gcd_dvd_right _ _
  have mod₁ : ThreeHeightSixGateCertificates.value f u % g = f.constant % g := by
    unfold ThreeHeightSixGateCertificates.value
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d₁ u), Nat.add_zero, Nat.mod_mod]
  have mod₂ : value B t % g = B.a % g := by
    unfold value
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d₂ t), Nat.add_zero, Nat.mod_mod]
  intro eq
  apply bad
  rw [← mod₁, ← mod₂, eq]

private theorem miss_used {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) :
    ∀ t, c ≠ value B t := by
  induction used with
  | primitive hit mem bare =>
      rename_i i u nd e
      exact miss_value (Row314SixColorWidth.mem_catalogue hit mem bare) u
  | via _ _ _ _ _ _ _ ih => exact ih

private theorem full_price (t : ℕ) : ¬Discounted (value B t) := by
  rintro ⟨_, h, _, _, _, ⟨z, _, used, _⟩, _⟩
  exact miss_used used t rfl

private theorem shield_price (t : ℕ)
    (cb : Callback (2*(3235 + 16384*addr t))) :
    old (value B t) = K*2^30*value B t := by
  have eq : Row314CommonRank.parent (2*(3235 + 16384*addr t)) = value B t := (address t).1
  have nd := full_price t
  have no : ¬Discounted (Row314CommonRank.parent (2*(3235 + 16384*addr t))) := by
    rw [eq]; exact nd
  refine Row314CriticalOriginal.at_shield (address t).2.2.1 ?_ nd
  rcases (cb.resolve_right no).1.1 with ⟨_, held⟩ | ⟨five, _⟩
  · rw [← eq]; exact held
  · omega

private theorem interior {x : ℕ} (org : origin x) : Row314JointInterior.Donors x := by
  rcases org with h | h | h | h | h | h
  · exact ⟨Row314JointInterior.b41472_12772, .b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩
  · exact ⟨Row314JointInterior.b13824_8882, .b13824_8882Path,
      Row314JointInterior.b13824_8882[1]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩
  · exact ⟨Row314JointInterior.b13824_8882, .b13824_8882Path,
      Row314JointInterior.b13824_8882[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩
  · exact ⟨Row314JointInterior.b13824_8882, .b13824_8882Path,
      Row314JointInterior.b13824_8882[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩
  · exact ⟨Row314JointInterior.b124416_65202, .b124416_65202Path,
      Row314JointInterior.b124416_65202[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩
  · exact ⟨Row314JointInterior.b124416_65202, .b124416_65202Path,
      Row314JointInterior.b124416_65202[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), h⟩

-- cap uses private stock_floor and the exact discounted/retained cases.
private theorem tariff (x : ℕ) (phase : x%2304 = 2098)
    (good : ((x-82)/288)%32768 ≠ 20871) (org : origin x) : old x ≤ K*x := by
  apply Row314PositiveFloor.cap
  refine ⟨phase, ?_, Or.inl (Or.inr (Or.inl (interior org)))⟩
  unfold Row314OwnThreeFourFive.Raised
  omega

private theorem agree (n : ℕ) : shortcutStep n = shortcut n := by
  rw [shortcutStep, shortcut]
  by_cases he : Even n
  · rw [if_pos he, if_pos (Nat.even_iff.mp he)]
  · rw [if_neg he, if_neg (mt Nat.even_iff.mpr he)]

theorem row2 (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Row314BoardOriginalRemaining.Required P (3235 + 16384*(677452354 + 1088391168*t)) := by
  simp only [Row314BoardOriginalRemaining.Required]
  intro _ cb _ _ below
  have eq : Row314CommonRank.parent (2*(3235 + 16384*addr t)) = value B t := (address t).1
  have local_inv : ∀ n, P n ↔ P (shortcut n) := fun n => (agree n) ▸ inv n
  change Below old P (Row314CommonRank.parent (2*(3235 + 16384*addr t))) at below
  change ThreeLowPairRank.Q P (Row314CommonRank.parent (2*(3235 + 16384*addr t)))
  rw [eq] at below ⊢
  exact pay (W:=old) (K:=K) (Nat.succ_pos _) local_inv t (shield_price t cb) tariff below

#print axioms row2
end CollatzConjecture.B14Row2Endpoint
