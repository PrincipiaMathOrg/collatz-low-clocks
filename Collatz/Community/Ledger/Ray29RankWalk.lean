import Collatz.Community.Ledger.RayWalletDistance

/-! All shortest words and first compulsory index on the X=-1 branch
of the original indexed Ray29SecondPool. -/
namespace CollatzConjecture.Ray29RankWalk
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast Ray29Pinned RaySynchronousPivot
open Ray29PinnedBarrier (valid label U follows launch)
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 72000000
set_option exponentiation.threshold 4096
set_option Elab.async false

def H : ℕ := 303
def R : ℕ := 4890985287324220840670861301161124686605027433245476975461087169355758992376779730601917070
def offset : ℤ := -254295712683
theorem anchor : follows R H offset := by unfold follows; decide +kernel

def bits : ℕ := 0x50a0000000000000000000000000000000000000000000000000000000000000000000000000000000000001428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050a1c0000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000028300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003402900008800000000000000000000000000000000000000000001c28000000000000000000000000000000000009000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000230000000000002400000000000000460001b00000240000000000000000000000000000480002400000000000d8000000000000000000000036000000000000007000000000000000000008c000000000000000000000000000000000000000000000000000000012000000000000000038000000000014280001c000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000003870000000000000000000000000000000000000000030e0000000000000000000000000012000001223000000000000000000e1c00000000000000006c000000001400000000001180000000000000000000000000000000000000000000000000000000000000000000000038500000088000000000000000000000000000000000000000000000000000000000000000000000000000000002850000000000000000000000000360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004868023000000000000000000000000000000000000000000000000000000000000014002c000480000000000230000000000000000000000000000340001b00000190000000000000000000000088000000001b00000000000d8000000000000000000000046000000000000006c0000000000000000000000000000000000000000000000000000000000000000000000000000118000000000000000000000000000000000014380000000000000001200000000000000000000000000000000000000000000000000000880130000d80000000000000000001200360001a0000000000000000000000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000000000000000000000000000e1c000000000000000070e0000000000000024000000000000000000014280000000000000000000000000000000000000023000000000000000000000000000000000000000000000000000000000000e00480002400000000000d8000000000001200000000000000240000d800000d80000000000000003870000460000000011800000000007000000000000000000380001b0000000000000048000000000d00000000000000000000000000000000000000000000000000000000000000000009000000000000000000000001c000000000000240001200000001b38000240000024000000000000000000000008e580000001c00000000000e00000000000000000000000480000000000000090000000000000000000000000000000000000000000000000001a0000000000000000500000000e000000000000000000000000000000000000000000000000000000000000000000000013004c00036000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000120000000000000a1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c0000000000000000000000004800000000000046000000000000004c00000000000000000000000000000000000a000000000000120000000240000000000000000000000000d80460001b00000002850000000000000000000000000000000000000000000000000000000000000000e1c000000000000000000000000000000000000000000005060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000003800000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000387000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000001c380000000000000000000000000000000000000000000000036000000000e00000000000900003800000009000000000000001200006c000009000000000000000000000001400000000070000000000038000000000e1c00000000001200000000000000000000000000001a008c000000000000000000000000009001300000000000000000000000000000000000460000000000000000000000000000000240000000000000000000000001200000000000000000000023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b004c000340000000000000000000000000000000230000000000000038500000000000006c014380000000000000000000000000000000000000000000000000000000000a14000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000140000000000000000000000000000007001c0000d800000000000000000000002850000000000000000000000000000000000000000000000000000000000000000000000100000000000000a1c000000000011800000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000900000000000000000000000000000000006c0000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000100003800000000000000000000000d80000000000000000000000000001c0070000380000000000240000000000002300000000000000460000000000000000000000000000000000068000000000000000000000e0000000000000000000000046000000000000006800000000000000000000000000000000000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000000000000
def flag (g : Form) := (bits >>> (7*(point R H g % 3253))) % 128
def fw (x : ℕ) := x%8
def bw (x : ℕ) := x/8%8

def arc (x c y : ℕ) : Prop :=
    (x=82 ∧ c=164 ∧ y=75) ∨
    (x=25 ∧ c=169 ∧ y=18) ∨
    (x=11 ∧ c=301 ∧ y=4) ∨
    (x=32 ∧ c=316 ∧ y=25) ∨
    (x=18 ∧ c=694 ∧ y=11) ∨
    (x=75 ∧ c=1168 ∧ y=4) ∨
    (x=25 ∧ c=1452 ∧ y=82)
instance (x c y : ℕ) : Decidable (arc x c y) := by unfold arc;infer_instance

def edge (x c y : ℕ) : Prop :=
  fw y ≤ fw x+1 ∧ fw x ≤ fw y+1 ∧ bw x ≤ bw y+1 ∧ bw y ≤ bw x+1 ∧
    (x=32 → c=316) ∧ (fw x + 1 + bw y ≤ 4 → arc x c y)
instance (x c y : ℕ) : Decidable (edge x c y) := by unfold edge;infer_instance

def cycles := (0:ℤ)::Ray29PinnedBarrier.cycles
theorem clock : cycles.all (fun j => decide ((f D)^[66] j=j)) = true := by decide +kernel
def scalar (g : Form) : ℤ :=
  (D:ℤ)*point R H g + offset*((point (R+2^H) H g:ℤ)-(point R H g:ℤ))
def good (g : Form) : Prop := valid g ∧ cycles.contains (scalar g)=true
instance (g : Form) : Decidable (good g) := by unfold good;infer_instance

def row (i : ℕ) : Prop :=
  good (get i) ∧ good (upper (get i)) ∧
  edge (flag (get i)) (2*i) (flag (upper (get i))) ∧
  edge (flag (upper (get i))) (2*i+1) (flag (get i))
instance (i : ℕ) : Decidable (row i) := by unfold row;infer_instance

theorem tips : good start ∧ good (upper start) ∧ flag start=32 ∧ flag (upper start)=4 := by
  decide +kernel

def block (n m : ℕ) := (List.range m).all (fun i => decide (row (i+n)))
theorem applyBlock {n m i : ℕ} (ok : block n m = true) (lo : n ≤ i) (hi : i<n+m) : row i := by
  have u : row (i-n+n) := of_decide_eq_true
    (List.all_eq_true.mp ok (i-n) (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel lo] at u

theorem section0 : block 0 90 = true := by decide +kernel
theorem section90 : block 90 90 = true := by decide +kernel
theorem section180 : block 180 90 = true := by decide +kernel
theorem section270 : block 270 90 = true := by decide +kernel
theorem section360 : block 360 90 = true := by decide +kernel
theorem section450 : block 450 90 = true := by decide +kernel
theorem section540 : block 540 90 = true := by decide +kernel
theorem section630 : block 630 90 = true := by decide +kernel
theorem section720 : block 720 90 = true := by decide +kernel
theorem section810 : block 810 90 = true := by decide +kernel
theorem section900 : block 900 90 = true := by decide +kernel
theorem section990 : block 990 79 = true := by decide +kernel

theorem stock_test (i : ℕ) (hi : i<1069) : row i := by
  by_cases h0 : i < 90
  · exact applyBlock section0 (by omega) (by omega)
  by_cases h90 : i < 180
  · exact applyBlock section90 (by omega) (by omega)
  by_cases h180 : i < 270
  · exact applyBlock section180 (by omega) (by omega)
  by_cases h270 : i < 360
  · exact applyBlock section270 (by omega) (by omega)
  by_cases h360 : i < 450
  · exact applyBlock section360 (by omega) (by omega)
  by_cases h450 : i < 540
  · exact applyBlock section450 (by omega) (by omega)
  by_cases h540 : i < 630
  · exact applyBlock section540 (by omega) (by omega)
  by_cases h630 : i < 720
  · exact applyBlock section630 (by omega) (by omega)
  by_cases h720 : i < 810
  · exact applyBlock section720 (by omega) (by omega)
  by_cases h810 : i < 900
  · exact applyBlock section810 (by omega) (by omega)
  by_cases h900 : i < 990
  · exact applyBlock section900 (by omega) (by omega)
  exact applyBlock section990 (by omega) (by omega)
#print axioms stock_test
open RayWalletDistance (Trace Usable Ready support)
theorem periodic {g : Form} (ok : good g) :
    returns D 65 ((step D)^[H] (launch g)) := by
  have eq : 2^(g.e+H)*(g.s/2^g.e) = g.s*2^H := by
    rw [pow_add,mul_right_comm,show 2^g.e*(g.s/2^g.e) = g.s from ok.1]
  have v : point (R+2^H) H g =
      point R H g + shortcutSlope (g.e+H) (value g R)*(g.s/2^g.e) := by
    have lift : value g (R+2^H) = value g R + 2^(g.e+H)*(g.s/2^g.e) := by
      rw [eq]
      unfold value
      ring
    unfold point
    rw [run_ok,run_ok,lift,shortcutIterate_add_pow]
  have ident : scalar g = ((step D)^[H] (launch g)).1 := by
    rw [Ray29PinnedBarrier.signed anchor g ok.1]
    unfold scalar
    rw [v,Int.natCast_add,add_sub_cancel_left]
    unfold point
    rw [run_ok]
    rfl
  have c : scalar g ∈ cycles := by simpa using ok.2
  have rt := of_decide_eq_true (List.all_eq_true.mp clock _ c)
  rw [ident] at rt
  exact rt

theorem ready {g : Form} (ok : good g) : Ready D U H 65 g := ⟨ok.1,periodic ok⟩

theorem entry (i : ℕ) (hi : i<pool.size) : pool[i]=get i := by
  have bound : i<1069 := by simpa only [pool,List.size_toArray,List.length_map,Ray29SecondPool.size] using hi
  obtain ⟨sz,h⟩ := indexed Ray29SecondPaths.agree_bank i (by omega)
  rw [Nat.zero_add] at h
  simpa only [pool,List.getElem_toArray] using h

theorem entry_ok (i : ℕ) (hi : i<pool.size) : row i := by
  apply stock_test
  simpa only [pool,List.size_toArray,List.length_map,Ray29SecondPool.size] using hi

theorem good_all (g : Form) (u : Usable pool g) : good g := by
  obtain ⟨i,b,hi,rfl⟩ := u
  have v := entry_ok i hi
  rw [entry i hi]
  cases b
  · exact v.1
  · exact v.2.1

theorem edges (i : ℕ) (hi : i<pool.size) (b : Bool) :
    good (side b pool[i]) ∧ good (side (!b) pool[i]) ∧
    edge (flag (side b pool[i])) (2*i+b.toNat) (flag (side (!b) pool[i])) := by
  have v := entry_ok i hi
  rw [entry i hi]
  cases b
  · exact ⟨v.1,v.2.1,v.2.2.1⟩
  · exact ⟨v.2.1,v.1,v.2.2.2⟩

variable {r h : ℕ} {z : ℤ} {p : List ℕ}

theorem propagate (eq : follows r h z) (g l : Form) (a : good g) (b : good l)
    (m : Match r h g l) : flag g = flag l := by
  have v := RayWalletDistance.transfer (show (D:ℤ)%2=1 by decide +kernel)
    anchor eq (ready a) (ready b) m
  have e := later v (le_refl H) (Nat.mod_eq_of_lt (show R<2^H by decide +kernel))
  unfold flag
  rw [e]

abbrev works (r h : ℕ) (p : List ℕ) := check pool r h (upper start) start p=true

theorem read_word (eq : follows r h z) (ok : works r h p) : Trace edge 32 p 4 := by
  have v := RayWalletDistance.record good flag (propagate eq) edges tips.1 tips.2.1 ok
  rwa [tips.2.2.1,tips.2.2.2] at v

theorem lower (eq : follows r h z) (ok : works r h p) :
    4 ≤ p.length ∧ 4 ≤ (support p).card := by
  have cost : ∀ (i : ℕ) (hi : i<pool.size),
      RayWalletDistance.Near (fw (flag pool[i])) (fw (flag (upper pool[i]))) := by
    intro i hi
    have e:=(edges i hi false).2.2
    exact ⟨e.2.1,e.1⟩
  have v := RayWalletDistance.distinct_gap good (fun g => fw (flag g))
    (fun a b ha hb m => congrArg fw (propagate eq a b ha hb m)) good_all cost tips.1 tips.2.1 ok
  rw [tips.2.2.1,tips.2.2.2] at v
  have u := RayWalletDistance.rise fw (fun _ _ _ e => e.1) (read_word eq ok)
  change 4 ≤ 0+p.length at u
  exact ⟨by omega,v⟩

theorem first (eq : follows r h z) (ok : works r h p) :
    (∃ q, p=316::q) ∧ 158 ∈ support p := by
  obtain ⟨c,q,y,rfl,e,_⟩ := RayWalletDistance.head (by decide : (32:ℕ)≠4) (read_word eq ok)
  have a : c=316 := e.2.2.2.2.1 rfl
  subst c
  refine ⟨⟨q,rfl⟩,List.mem_toFinset.mpr (List.mem_map.mpr ?_)⟩
  exact ⟨316,List.mem_cons_self,rfl⟩

def leftPath : List ℕ := [316,169,694,301]
def rightPath : List ℕ := [316,1452,164,1168]
def r112 : ℕ := 3519593217227769088135577837517454
def r172 : ℕ := 3624989697773955878034710331256520140283323199535758

theorem both : works r112 112 leftPath ∧ works r172 172 rightPath := by
  constructor <;> apply fast_check Ray29SecondPaths.agree_bank <;> decide +kernel

def suffix (x : ℕ) (p : List ℕ) : Prop :=
  (x=32 ∧ (p=leftPath ∨ p=rightPath)) ∨
  (x=25 ∧ (p=[169,694,301] ∨ p=[1452,164,1168])) ∨
  (x=18 ∧ p=[694,301]) ∨ (x=82 ∧ p=[164,1168]) ∨
  (x=11 ∧ p=[301]) ∨ (x=75 ∧ p=[1168]) ∨ (x=4 ∧ p=[])

theorem suffixes {x y : ℕ} (w : Trace arc x p y) (endAt : y=4) : suffix x p := by
  induction w with
  | done => subst_vars; simp [suffix]
  | step e _ ih =>
    have h:=ih endAt
    unfold arc at e
    rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [suffix,leftPath,rightPath] at h ⊢ <;> assumption

theorem only_short (eq : follows r h z) (ok : works r h p) (short : p.length ≤ 4) :
    p=leftPath ∨ p=rightPath := by
  have sub := RayWalletDistance.restrict fw bw 4 arc
    (fun _ _ _ e => e.1) (fun _ _ _ e => e.2.2.1)
    (fun _ _ _ e => e.2.2.2.2.2) (read_word eq ok)
    (by change 0+p.length+0 ≤ 4;omega)
  simpa [suffix] using suffixes sub rfl

theorem tree_obstruction {t : Tree} (ok : verify pool start (upper start) 0 0 t=true) :
    ∃ p, RayWalletDistance.leaf t p ∧ 4 ≤ (support p).card ∧
      158 ∈ support p ∧ (∃ q, p=316::q) ∧ (p.length≤4 → p=leftPath ∨ p=rightPath) := by
  obtain ⟨p,m,c⟩:=RayWalletDistance.forced_leaf (show (D:ℤ)%2=1 by decide +kernel)
    anchor (fun g u => ready (good_all g u)) (ready tips.1) (ready tips.2.1) ok
  exact ⟨p,m,(lower anchor c).2,(first anchor c).2,(first anchor c).1,only_short anchor c⟩

#print axioms lower
#print axioms first
#print axioms both
#print axioms only_short
#print axioms tree_obstruction

section Schedule
variable {r' h' : ℕ} {z' : ℤ}

theorem forward {s t : Form} (eq : follows r h z) (laterEq : follows r' h' z')
    (le : h≤h') (a : good s) (b : good t) (m : Match r h s t) : Match r' h' s t := by
  have e : (step D)^[h] (launch s) = (step D)^[h] (launch t) := by
    rw [Ray29PinnedBarrier.signed eq _ a.1, Ray29PinnedBarrier.signed eq _ b.1,
      Ray29PinnedBarrier.labels_match m]
  have q : (step D)^[h'] (launch s) = (step D)^[h'] (launch t) := by
    rw [show h'=h'-h+h by omega,Function.iterate_add_apply,Function.iterate_add_apply,e]
  rw [Ray29PinnedBarrier.signed laterEq _ a.1,Ray29PinnedBarrier.signed laterEq _ b.1] at q
  exact RayWalletDistance.match_of_label a.1 b.1
    (RaySynchronousPivot.inject (show (D:ℤ)%2=1 by decide +kernel) z' q)

theorem advance (eq : follows r h z) (laterEq : follows r' h' z') (le : h≤h')
    (ok : works r h p) : works r' h' p := by
  suffices aux : ∀ s, good s → check pool r h (upper start) s p=true →
      check pool r' h' (upper start) s p=true from aux _ tips.1 ok
  clear ok
  induction p with
  | nil =>
    intro s hs v
    unfold check at v ⊢
    exact decide_eq_true (forward eq laterEq le hs tips.2.1 (of_decide_eq_true v))
  | cons c w ih =>
    intro s hs v
    by_cases hi : c/2<pool.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at v ⊢
      have bothPorts := edges (c/2) hi (c%2==1)
      exact ⟨forward eq laterEq le hs bothPorts.1 v.1,ih _ bothPorts.2.1 v.2⟩
    · simp [check,hi] at v

def r111 := 923444787960355273870329672907406
def r171 := 631834344520266701553563793853572516027973351520910

theorem dates : follows r111 111 (-301378858569) ∧ follows r112 112 (-574333734006) ∧
    follows r171 171 (-178856751483) ∧ follows r172 172 (-513072680463) := by
  unfold follows
  decide +kernel

theorem too_early : ¬works r111 111 leftPath ∧ ¬works r171 171 rightPath := by
  unfold works
  decide +kernel

theorem left_iff (eq : follows r h z) : works r h leftPath ↔ 112 ≤ h := by
  constructor
  · intro v
    by_contra! bad
    exact too_early.1 (advance eq dates.1 (by omega) v)
  · intro le
    exact advance dates.2.1 eq le both.1

theorem right_iff (eq : follows r h z) : works r h rightPath ↔ 172 ≤ h := by
  constructor
  · intro v
    by_contra! bad
    exact too_early.2 (advance eq dates.2.2.1 (by omega) v)
  · intro le
    exact advance dates.2.2.2 eq le both.2

theorem schedule (eq : follows r h z) :
    (works r h p ∧ p.length ≤ 4) ↔
    (p=leftPath ∧ 112 ≤ h) ∨ (p=rightPath ∧ 172 ≤ h) := by
  constructor
  · rintro ⟨ok,len⟩
    rcases only_short eq ok len with rfl|rfl
    · exact .inl ⟨rfl,(left_iff eq).mp ok⟩
    · exact .inr ⟨rfl,(right_iff eq).mp ok⟩
  · rintro (⟨rfl,le⟩|⟨rfl,le⟩)
    · exact ⟨(left_iff eq).mpr le,by decide⟩
    · exact ⟨(right_iff eq).mpr le,by decide⟩

#print axioms schedule
end Schedule
end
end CollatzConjecture.Ray29RankWalk
