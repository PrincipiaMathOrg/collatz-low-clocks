import Collatz.Community.Ledger.ThreeLow303Nineteen
import Collatz.Community.Ledger.ThreeRow314Height37Residue
import Collatz.Community.Ledger.ThreeSeedTower314
/-! Complete row314 exact height37 under the unchanged common W19.
Reuse the admitted116-class tab37 and319 helper occurrences without refining its
coverage or recomputing any ordinary path. One constant/stride price certificate
uses the same243-times-original-parent budget; only two224 helper occurrences
need the1024 bound. Private fee19_spec is the shared Low303 payment theory.
The all-depth seed314 guard from ThreeRemaining303AndSeed is also restored
under the same W19:64*helper<3*parent pays even the1024 cap at243*parent.
This preserves prior theory and does not claim a new whole-height closure.
The sole public iff preserves224/303 verbatim and combines all paid314 heights
at least36. Remaining314 is below32 or exactly33/35, with companion61 and existing all-depth seed exclusions.
Connection to Collatz: all three remaining callbacks at ReachesOne imply global
positive1mod9 agreement, then the accepted weighted-tripling closure and both
noDivergentOrbit/noNontrivialCycle. Those callbacks remain open.
Credits: the complete37 data/coverage and ordinary APIs belong to the admitted
ThreeRow314Height37Residue/Height34Residue/Height38Residue modules. No new rank,
orbit, word search, cofactor split, or general Below conversion is introduced.
-/
namespace CollatzConjecture.ThreeRow314ThirtySevenNineteen
open TriplingNineStackedThree ThreeRow314Height38Residue
  ThreeRow314Height34Residue ThreeRow314Height37Residue ThreeSaturated224Nineteen
open private fee19 fee19_spec from Collatz.Community.Ledger.ThreeLow303Nineteen
open private low_price from Collatz.Community.Ledger.ThreeSaturated224Nineteen
private abbrev B19 := TriplingAgreementBelowWith W19
private def paidCheck (b0 Bc : ℕ) (h : ℕ × ℕ × ℕ) : Bool :=
  decide (fee19 h.1 h.2.1 h.2.2 * h.1 < 243*b0 ∧
    fee19 h.1 h.2.1 h.2.2 * (2^h.2.1*3^h.2.2) ≤ 243*Bc)
private theorem tab37_paid : tab37.all (fun e =>
    e.2.2.all (paidCheck ((2^41*e.2.1+2)/9) (2^(41+e.1)*9))) = true := by
  decide +kernel
section Sound
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp
private theorem helper_price_iff (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ)
    (hok : okH b0 Bc h = true) (guard : paidCheck b0 Bc h = true)
    (floor : 243*(b0+Bc*m) ≤ W19 (b0+Bc*m))
    (bl : B19 P (b0+Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1+3^(arm h.1 h.2.1 h.2.2).2*m) ↔
      P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1+3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  obtain ⟨c,S,E⟩ := h
  simp only [okH,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨ht,_⟩,_⟩ := hok
  have good : fee19 c S E*c<243*b0 ∧ fee19 c S E*(2^S*3^E)≤243*Bc :=
    of_decide_eq_true guard
  obtain ⟨pos,m9,price⟩ := fee19_spec c S E m ht
  have c1 : 1≤c := by
    have := (tariff_spec c S E 0 ht).2.1
    simp only [Nat.mul_zero,Nat.add_zero] at this
    omega
  have q : P (c+2^S*3^E*m) ↔ P (9*(c+2^S*3^E*m)-1) := by
    apply bl _ pos m9
    have slope := Nat.mul_le_mul_right m good.2
    have total : fee19 c S E*(c+2^S*3^E*m)<243*(b0+Bc*m) := by
      rw [mul_add,show fee19 c S E*(2^S*3^E*m)=fee19 c S E*(2^S*3^E)*m by ring]
      have : 243*(b0+Bc*m)=243*b0+243*Bc*m := by ring
      omega
    omega
  have e9 : 9*(c+2^S*3^E*m)-1=(9*c-1)+2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m)=2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [←arm_iff hp,←arm_iff hp]
  exact q
private theorem walk_paid (b0 Bc m:ℕ) (floor:243*(b0+Bc*m)≤W19 (b0+Bc*m))
    (bl:B19 P (b0+Bc*m)):
    ∀ (cert:List (ℕ × ℕ × ℕ)) (cur fin:ℕ × ℕ),cert.all (okH b0 Bc)=true→cert.all (paidCheck b0 Bc)=true→
      walk cur cert=some fin→(P (cur.1+3^cur.2*m)↔P (fin.1+3^fin.2*m)):=by
  intro cert
  induction cert with
  | nil=> intro cur fin _ _ hw; simp only [walk,Option.some.injEq] at hw; rw [hw]
  | cons h rest ih=>
    intro cur fin hall safe hw
    simp only [List.all_cons,Bool.and_eq_true] at hall safe
    have hh:=helper_price_iff hp b0 Bc m h hall.1 safe.1 floor bl
    simp only [walk] at hw
    by_cases h1:cur=arm h.1 h.2.1 h.2.2
    · rw [ite_eq_left h1] at hw
      rw [h1]; exact hh.trans (ih _ _ hall.2 safe.2 hw)
    · rw [ite_eq_right h1] at hw
      by_cases h2:cur=arm (9*h.1-1) h.2.1 (h.2.2+2)
      · rw [ite_eq_left h2] at hw
        rw [h2]; exact hh.symm.trans (ih _ _ hall.2 safe.2 hw)
      · rw [ite_eq_right h2] at hw
        exact absurd hw (by simp)

private theorem class_paid (a t r:ℕ) (cert:List (ℕ × ℕ × ℕ)) (hc:check a t r cert=true)
    (safe:cert.all (paidCheck ((2^(a+4)*r+2)/9) (2^(a+4+t)*9))=true) (h n m:ℕ) (hh:46+162*h=2^a*n) (hm:n=r+2^t*81*m)
    (bl:B19 P (82+288*h)):
    P (82+288*h)↔P (9*(82+288*h) - 1):=by
  have floor:243*(82+288*h)≤W19 (82+288*h):=by
    rw [low_price (Or.inr (Or.inr (by omega))) (by intro hh; omega) (by intro hh; omega), residueRank_314]; split <;> omega
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨h9,hall⟩,hw⟩:=hc
  set b0:=(2^(a+4)*r+2)/9 with hb0
  have e9:9*b0=2^(a+4)*r+2:=by omega
  have hb:82+288*h=b0+2^(a+4+t)*9*m:=by
    have h1:9*(82+288*h)=2+16*(46+162*h):=by ring
    rw [hh,hm] at h1
    have h2:2+16*(2^a*(r+2^t*81*m))=9*(b0+2^(a+4+t)*9*m):=by
      rw [mul_add 9,e9]; ring
    omega
  rw [hb] at bl floor ⊢
  have lo:P (b0+2^(a+4+t)*9*m)↔P ((arm b0 (a+4+t) 2).1+3^(arm b0 (a+4+t) 2).2*m):=by
    rw [show b0+2^(a+4+t)*9*m=b0+2^(a+4+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1:1≤b0:=by omega
  have up:P (9*(b0+2^(a+4+t)*9*m) - 1)↔
      P ((arm (9*b0-1) (a+4+t) 4).1+3^(arm (9*b0-1) (a+4+t) 4).2*m):=by
    have:9*(b0+2^(a+4+t)*9*m) - 1=(9*b0 - 1)+2^(a+4+t)*3^4*m:=by
      have:9*(2^(a+4+t)*9*m)=2^(a+4+t)*3^4*m:=by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo,up]
  exact walk_paid hp b0 _ m floor bl cert _ _ hall safe hw

private theorem tree_paid (a tmax r1:ℕ) (tab:List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hok:tab.all (fun e=> check a e.1 e.2.1 e.2.2)=true)
    (safe:tab.all (fun e=> e.2.2.all (paidCheck ((2^(a+4)*e.2.1+2)/9) (2^(a+4+e.1)*9)))=true)
    (hcov:covT tab tmax 1 r1=true) (hroot:covers a 1 [(1,r1,[])]=true) (ha:1≤a)
    (h n:ℕ) (hn:n % 2=1) (hh:46+162*h=2^a*n)
    (bl:B19 P (82+288*h)):
    P (82+288*h)↔P (9*(82+288*h) - 1):=by
  obtain ⟨e0,he0,hr0⟩:=covers_sound a 1 [(1,r1,[])] hroot le_rfl ha h n hn hh
  simp only [List.mem_singleton] at he0
  subst he0
  obtain ⟨e,he,hr⟩:=covT_sound tab tmax 1 r1 n hcov hr0
  have hc:check a e.1 e.2.1 e.2.2=true:=List.all_eq_true.mp hok e he
  have hm:n=e.2.1+2^e.1*81*(n / (2^e.1*81)):=by
    have:=Nat.mod_add_div n (2^e.1*81); rw [hr] at this; omega
  exact class_paid hp a e.1 e.2.1 e.2.2 hc (List.all_eq_true.mp safe e he) h n _ hh hm bl


private theorem whole37 (h n : ℕ) (hn : n%2=1) (eq : 46+162*h=2^37*n)
    (below : B19 P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  exact tree_paid hp 37 43 77 tab37 tab37_ok tab37_paid tab37_cov
    (by decide +kernel) (by norm_num) h n hn eq below
end Sound
open private cap_bottom from Collatz.Community.Ledger.ThreeSaturated224Nineteen
private theorem seed_paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h g w : ℕ) (eq : 3*(82+288*h)=278+4^(g+11)*w)
    (phase : (3^(g+8)*w)%32=19)
    (below : TriplingAgreementBelowWith W19 P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  let B := 1+3^(g+8)*w
  have row : (278+4^(g+11)*w)%27=3 := by rw [←eq]; omega
  obtain ⟨_,hb,pb,_,_,_,_,_,_,_,link⟩ :=
    ThreeSeedTower314.seed314 hp g w (82+288*h) B row phase eq rfl
  apply link.mpr
  apply below B pb (by omega)
  have price := cap_bottom (Or.inl hb)
  have floor : 243*(82+288*h)≤W19 (82+288*h) := by
    rw [low_price (Or.inr (Or.inr (by omega)))
      (by intro hh; omega) (by intro hh; omega), residueRank_314]
    split <;> omega
  have uv : 3^g*w≤4^g*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by omega) g)
  have e4 : 4^(g+11)*w=4194304*(4^g*w) := by ring
  have e3 : B=1+6561*(3^g*w) := by dsimp [B]; ring
  rw [e4] at eq
  have strict : 64*B<3*(82+288*h) := by omega
  omega

private theorem odd_exact (a x n : ℕ) (eq : x=2^a*n) (hn : ¬2^(a+1) ∣ x) : n%2=1 := by
  by_contra h
  obtain ⟨m,hm⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  apply hn
  rw [eq,hm,pow_succ]
  exact ⟨m,by ring⟩
theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k : ℕ, ¬2^19 ∣ 56+72*k →
        TriplingAgreementBelowWith W19 P (244+288*k) →
        (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
     (∀ i : ℕ,
        ¬(((2^31 ∣ 272+432*i) ∧ ¬2^32 ∣ 272+432*i) ∨
          ((2^33 ∣ 272+432*i) ∧ ¬2^34 ∣ 272+432*i) ∨
          ((2^35 ∣ 272+432*i) ∧ ¬2^36 ∣ 272+432*i) ∨
          (2^37 ∣ 272+432*i)) →
        TriplingAgreementBelowWith W19 P (91+144*i) →
        (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
     (∀ h : ℕ,
        ¬((2^36 ∣ 46+162*h) ∨
          ((2^32 ∣ 46+162*h) ∧ ¬2^33 ∣ 46+162*h) ∨
          ((2^34 ∣ 46+162*h) ∧ ¬2^35 ∣ 46+162*h) ∨
          (2^61 ∣ 56+216*h) ∨
          (∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧
            (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith W19 P (82+288*h) →
        (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨h224,h303,h314⟩
    apply (ThreeLow303Nineteen.residue_agreement_iff_remaining hp).mpr
    refine ⟨h224,h303,?_⟩
    intro h noOld below
    by_cases high37 : 2^37 ∣ 46+162*h
    · obtain ⟨n,eq⟩ := high37
      exact whole37 hp h n (odd_exact 37 _ n eq (fun hi => noOld (Or.inl hi))) eq below
    by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
    · obtain ⟨g,w,eq,phase⟩ := seed
      exact seed_paid hp h g w eq phase below
    apply h314 h ?_ below
    intro bad
    rcases bad with hi | hi | hi | hi | hi
    · exact noOld (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,high37⟩))))
    · exact noOld (Or.inr (Or.inl hi))
    · exact noOld (Or.inr (Or.inr (Or.inl hi)))
    · exact noOld (Or.inr (Or.inr (Or.inr (Or.inr hi))))
    · exact seed hi
#print axioms whole37
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow314ThirtySevenNineteen
