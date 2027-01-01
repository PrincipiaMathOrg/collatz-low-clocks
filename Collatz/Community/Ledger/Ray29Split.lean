import Collatz.Community.Ledger.Ray29Pinned

/-! Exact first joining depth for a whole binary cylinder. Ticket edges have
no time dependence. For a form edge we transport BOTH the constant and slope
by testing two consecutive points in the descendant progression. -/
namespace CollatzConjecture.Ray29Split
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast Ray29Pinned
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem align {s e h H : ℕ} (a : 2^(e+h)*(s*2^h/2^(e+h))=s*2^h) :
    2^(e+H)*(s*2^H/2^(e+H))=s*2^H := by
  rw [pow_add,Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^h),mul_right_comm] at a
  rw [pow_add,Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^H),mul_right_comm,
    Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^h) a]

theorem persist {r h R H : ℕ} {f g : Form} (old : Match r h f g)
    (le : h ≤ H) (sub : R%2^h=r) : Match R H f g := by
  apply exact_match
  unfold numer
  dsimp only
  apply decide_eq_true
  refine ⟨align old.1,align old.2.1,later old le sub,?_⟩
  have sub' : (R+2^H)%2^h=r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 le),Nat.add_zero,Nat.mod_mod,sub]
  simpa only [point,value,Nat.mul_add,←Nat.add_assoc] using later old le sub'

/-- Two buyer ports and m helper pairs. Only a helper can be crossed directly. -/
def Edge (F : ℕ → Form) (m r h i j : ℕ) : Prop :=
  i<2*m+2 ∧ j<2*m+2 ∧
   (Match r h (F i) (F j) ∨ (2≤ i ∧ i/2=j/2 ∧ i≠j))

abbrev Walk (F : ℕ → Form) (m r h : ℕ) := Relation.ReflTransGen (Edge F m r h)

variable {F : ℕ → Form} {m r h R H i j : ℕ}

theorem down (e : Edge F m r h i j) (le : h ≤ H) (sub : R%2^h=r) :
    Edge F m R H i j :=
  ⟨e.1,e.2.1,e.2.2.imp_left (fun eq => persist eq le sub)⟩

theorem child (e : Edge F m r h i j) (hr : r < 2^h) (b : Bool) :
    Edge F m (r+2^h*b.toNat) (h+1) i j :=
  down e (by omega) (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr])

theorem carry (p : Walk F m r h i j) (le : h ≤ H) (sub : R%2^h=r) :
    Walk F m R H i j := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (down e le sub)

theorem colour (c : ℕ → Bool) (tag : ℕ → Bool)
    (label : ∀ i, i<2*m+2 → c i = tag (point R H (F i)))
    (cross : ∀ i j, i<2*m+2 → j<2*m+2 → 2≤ i → i/2=j/2 → c i=c j)
    (p : Walk F m R H i j) : c i = c j := by
  induction p with
  | refl => rfl
  | @tail u v _ e ih =>
    apply ih.trans
    rcases e with ⟨hu,hv,a|⟨lo,same,_⟩⟩
    · rw [label u hu,label v hv,show point R H (F u)=point R H (F v) by
        unfold point
        rw [run_ok,run_ok]
        exact a.2.2.1]
    · exact cross u v hu hv lo same

def addr : ℕ := 85256784123507458883
def port (i : ℕ) : Form := side (i%2 == 1) (if i<2 then start else get (i/2-1))
def inside (i : ℕ) : Bool :=
  i == 1 || (decide (2 ≤ i) && [42,57,61,107,151,585].contains (i/2))
def key (x : ℕ) : Bool := [622118666796755111132701,2975574297610208997139257685652,
    241021518106426928768279872537769,723064554319280786304839617618690].contains x
def testPort (i : ℕ) : Bool :=
  let f := port i
  inside i == key (point addr 68 f) && decide (f.s%2^(f.e+1)=2^f.e)

def block (n m : ℕ) := (List.range m).all (fun i => testPort (i+n))
theorem applyBlock {n m i : ℕ} (ok : block n m = true) (lo : n ≤ i) (hi : i<n+m) :
    testPort i = true := by
  have u : testPort (i-n+n)=true := List.all_eq_true.mp ok (i-n) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel lo] at u

theorem section0 : block 0 214 = true := by decide +kernel
theorem section214 : block 214 214 = true := by decide +kernel
theorem section428 : block 428 214 = true := by decide +kernel
theorem section642 : block 642 214 = true := by decide +kernel
theorem section856 : block 856 214 = true := by decide +kernel
theorem section1070 : block 1070 214 = true := by decide +kernel
theorem section1284 : block 1284 214 = true := by decide +kernel
theorem section1498 : block 1498 214 = true := by decide +kernel
theorem section1712 : block 1712 214 = true := by decide +kernel
theorem section1926 : block 1926 214 = true := by decide +kernel

theorem port_test (i : ℕ) (hi : i<2140) : testPort i = true := by
  by_cases h0 : i < 214
  · exact applyBlock section0 (by omega) (by omega)
  by_cases h214 : i < 428
  · exact applyBlock section214 (by omega) (by omega)
  by_cases h428 : i < 642
  · exact applyBlock section428 (by omega) (by omega)
  by_cases h642 : i < 856
  · exact applyBlock section642 (by omega) (by omega)
  by_cases h856 : i < 1070
  · exact applyBlock section856 (by omega) (by omega)
  by_cases h1070 : i < 1284
  · exact applyBlock section1070 (by omega) (by omega)
  by_cases h1284 : i < 1498
  · exact applyBlock section1284 (by omega) (by omega)
  by_cases h1498 : i < 1712
  · exact applyBlock section1498 (by omega) (by omega)
  by_cases h1712 : i < 1926
  · exact applyBlock section1712 (by omega) (by omega)
  exact applyBlock section1926 (by omega) (by omega)

theorem clocks {i : ℕ} (hi : i<2140) :
    (port i).s%2^((port i).e+1) = 2^(port i).e :=
  by
    have ok:=port_test i hi
    simp only [testPort,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.2

theorem separation (p : Walk port 1069 addr 68 i j) : inside i=inside j := by
  apply colour inside key _ _ p
  · intro k hk
    have ok:=port_test k hk
    simp only [testPort,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1
  · intro u v _ _ hu same
    have hv : 2 ≤ v := by omega
    simp only [inside,beq_eq_false_iff_ne.mpr (show u≠1 by omega),
      beq_eq_false_iff_ne.mpr (show v≠1 by omega),decide_eq_true hu,decide_eq_true hv,same]

theorem early (le : h ≤ 68) : ¬ Walk port 1069 (addr%2^h) h 0 1 := by
  intro p
  exact (by decide : inside 0 ≠ inside 1) (separation (carry p le rfl))

theorem meet {u v : ℕ} (lo : u<2140) (hi : v<2140) (ok : numer r h (port u) (port v)=true) :
    Edge port 1069 r h u v := ⟨lo,hi,.inl (exact_match ok)⟩

theorem swapTicket {u v : ℕ} (ok : u<2140 ∧ v<2140 ∧ 2 ≤ u ∧ u/2=v/2 ∧ u≠v) :
    Edge port 1069 r h u v := ⟨ok.1,ok.2.1,.inr ok.2.2⟩

theorem component (i : ℕ) : Walk port 1069 addr 68 1 i ↔
    i ∈ [1,84,85,114,115,122,123,214,215,302,303,1170,1171] := by
  constructor
  · intro p
    have hi : i<2140 := by
      cases p with
      | refl => decide
      | tail _ e => exact e.2.1
    have he : inside i = true := (separation p).symm
    simp [inside] at he
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  · intro h
    have u : Walk port 1069 addr 68 1 302 :=
      .single (meet (by decide) (by decide) (by decide +kernel))
    have v : Walk port 1069 addr 68 1 303 := .tail u (swapTicket (by decide))
    have w : Walk port 1069 addr 68 1 114 := .tail v (meet (by decide) (by decide) (by decide +kernel))
    have x : Walk port 1069 addr 68 1 123 := .tail v (meet (by decide) (by decide) (by decide +kernel))
    have z : Walk port 1069 addr 68 1 1171 :=
      .single (meet (by decide) (by decide) (by decide +kernel))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .refl
    · exact .tail v (meet (by decide) (by decide) (by decide +kernel))
    · exact .tail v (meet (by decide) (by decide) (by decide +kernel))
    · exact w
    · exact .tail w (swapTicket (by decide))
    · exact .tail x (swapTicket (by decide))
    · exact x
    · exact .tail v (meet (by decide) (by decide) (by decide +kernel))
    · exact .tail v (meet (by decide) (by decide) (by decide +kernel))
    · exact u
    · exact v
    · exact .tail z (swapTicket (by decide))
    · exact z

theorem contacts :
    Match addr 69 (port 1170) (port 1108) ∧ Match addr 69 (port 1170) (port 1109) ∧
    Match addr 69 (port 1170) (port 1127) ∧ Match addr 69 (port 1170) (port 1147) :=
  ⟨exact_match (by decide +kernel),exact_match (by decide +kernel),
   exact_match (by decide +kernel),exact_match (by decide +kernel)⟩

theorem left : Walk port 1069 addr 69 0 1 := by
  have a : Walk port 1069 addr 69 0 1639 := .single (meet (by decide) (by decide) (by decide +kernel))
  have b : Walk port 1069 addr 69 0 1638 := .tail a (swapTicket (by decide))
  have c : Walk port 1069 addr 69 0 1126 := .tail b (meet (by decide) (by decide) (by decide +kernel))
  have d : Walk port 1069 addr 69 0 1127 := .tail c (swapTicket (by decide))
  have e : Walk port 1069 addr 69 0 1170 := .tail d (meet (by decide) (by decide) (by decide +kernel))
  have f : Walk port 1069 addr 69 0 1171 := .tail e (swapTicket (by decide))
  exact .tail f (meet (by decide) (by decide) (by decide +kernel))

theorem right : Walk port 1069 (addr+2^68) 69 0 1 := by
  have a : Walk port 1069 (addr+2^68) 69 0 2055 := .single (meet (by decide) (by decide) (by decide +kernel))
  have b : Walk port 1069 (addr+2^68) 69 0 2054 := .tail a (swapTicket (by decide))
  have c : Walk port 1069 (addr+2^68) 69 0 2104 := .tail b (meet (by decide) (by decide) (by decide +kernel))
  have d : Walk port 1069 (addr+2^68) 69 0 2105 := .tail c (swapTicket (by decide))
  have e : Walk port 1069 (addr+2^68) 69 0 991 := .tail d (meet (by decide) (by decide) (by decide +kernel))
  have f : Walk port 1069 (addr+2^68) 69 0 990 := .tail e (swapTicket (by decide))
  exact .tail f (meet (by decide) (by decide) (by decide +kernel))

theorem checks :
    check pool addr 69 (upper start) start [1637,1124,1168]=true ∧
    check pool (addr+2^68) 69 (upper start) start [2053,2102,989]=true :=
  ⟨fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ (by decide +kernel),
    fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ (by decide +kernel)⟩

theorem threshold {t d : ℕ} (sub : t%2^68=addr) :
    Walk port 1069 (t%2^d) d 0 1 ↔ 69 ≤ d := by
  constructor
  · intro p
    by_contra! small
    have le : d ≤ 68 := by omega
    apply early le
    rw [←sub,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)]
    exact p
  · intro le
    have two : t%2^69=addr ∨ t%2^69=addr+2^68 := by
      have he : t%2^69%2^68=addr := by
        rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 68 ≤ 69))]
      unfold addr at *
      omega
    have p : Walk port 1069 (t%2^69) 69 0 1 := by
      rcases two with a|b
      · rw [a];exact left
      · rw [b];exact right
    exact carry p le (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le))

#print axioms child
#print axioms component
#print axioms checks
#print axioms threshold

end
end CollatzConjecture.Ray29Split
