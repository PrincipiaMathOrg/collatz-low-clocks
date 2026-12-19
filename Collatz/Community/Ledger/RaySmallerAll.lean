import Collatz.Community.Ledger.RayComponentReduction
/-! Backward enumeration of affine shortcut paths, used on the upper b81 case.
The catalogue census is separate. -/
namespace CollatzConjecture.RayClockReverse
open RayComponentCore
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def predecessors (y : Label) : List Label :=
  (2*y.1,2*y.2) :: (if y.1%3=2 ∧ y.2%3=0 then [((2*y.1-1)/3,2*(y.2/3))] else [])

theorem exact_one (x y : Label) :
    x ∈ predecessors y ↔ x.2%2=0 ∧ advance x=y := by
  rcases x with ⟨a,s⟩
  rcases y with ⟨b,t⟩
  unfold predecessors advance
  dsimp only
  split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega

def rewind : ℕ → Label → List Label
  | 0, y => [y]
  | n+1, y => (rewind n y).flatMap predecessors

def Forced : ℕ → Label → Label → Prop
  | 0, x, y => x=y
  | n+1, x, y => x.2%2=0 ∧ Forced n (advance x) y

theorem exact_many (n : ℕ) (x y : Label) :
    x ∈ rewind n y ↔ Forced n x y := by
  induction n generalizing x with
  | zero => simp [rewind,Forced]
  | succ n ih =>
    rw [rewind,List.mem_flatMap,Forced]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨ev,rfl⟩:= (exact_one _ _).mp h
      exact ⟨ev, (ih _).mp hz⟩
    · rintro ⟨ev,h⟩
      exact ⟨_,(ih _).mpr h,(exact_one _ _).mpr ⟨ev,rfl⟩⟩

theorem reverse_iff (n : ℕ) (x y : Label) (h : 2^n ∣ x.2) :
    x ∈ rewind n y ↔ RayComponentCore.norm x n=y := by
  rw [exact_many]
  induction n generalizing x with
  | zero => simp [Forced,RayComponentCore.norm]
  | succ n ih =>
    obtain ⟨q,hq⟩:=h
    rw [pow_succ, Nat.mul_right_comm] at hq
    have ev : x.2%2=0 := by omega
    have rest : 2^n ∣ (advance x).2 := by
      have he : x.2/2=2^n*q := by omega
      unfold advance
      rw [if_pos ev]
      split
      · exact ⟨q,he⟩
      · exact ⟨3*q,by dsimp only;rw [he];ring⟩
    rw [Forced,RayComponentCore.norm,ih (advance x) rest]
    simp only [ev,true_and]

theorem low_eight (q u : ℕ) :
    RayComponentCore.norm (2098+2304*q,256*u) 8=(665+729*q,81*u) := by
  rw [RayComponentCore.norm,show advance (2098+2304*q,256*u)=(1049+1152*q,128*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (1049+1152*q,128*u)=(1574+1728*q,192*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (1574+1728*q,192*u)=(787+864*q,96*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (787+864*q,96*u)=(1181+1296*q,144*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (1181+1296*q,144*u)=(1772+1944*q,216*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (1772+1944*q,216*u)=(886+972*q,108*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (886+972*q,108*u)=(443+486*q,54*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (443+486*q,54*u)=(665+729*q,81*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rfl

theorem high_eight (q u : ℕ) :
    RayComponentCore.norm (18881+20736*q,2304*u) 8=(5975+6561*q,729*u) := by
  rw [RayComponentCore.norm,show advance (18881+20736*q,2304*u)=(28322+31104*q,3456*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (28322+31104*q,3456*u)=(14161+15552*q,1728*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (14161+15552*q,1728*u)=(21242+23328*q,2592*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (21242+23328*q,2592*u)=(10621+11664*q,1296*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (10621+11664*q,1296*u)=(15932+17496*q,1944*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (15932+17496*q,1944*u)=(7966+8748*q,972*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (7966+8748*q,972*u)=(3983+4374*q,486*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rw [RayComponentCore.norm,show advance (3983+4374*q,486*u)=(5975+6561*q,729*u) by
    unfold advance;dsimp only;split_ifs <;> simp only [Prod.mk.injEq] <;> omega]
  rfl

theorem low_rewind (q u n : ℕ) (y : Label) (hu : 2^n ∣ u) :
    (665+729*q,81*u) ∈ rewind n y ↔ RayComponentCore.norm (2098+2304*q,256*u) (8+n)=y := by
  rw [reverse_iff n _ _ (dvd_mul_of_dvd_right hu 81)]
  have cat (a : Label) (i j : ℕ) : RayComponentCore.norm a (i+j)=RayComponentCore.norm (RayComponentCore.norm a i) j := by
    induction i generalizing a with
    | zero => simp [RayComponentCore.norm]
    | succ i ih => rw [Nat.succ_add,RayComponentCore.norm,ih,RayComponentCore.norm]
  rw [cat,low_eight]

theorem high_rewind (q u n : ℕ) (y : Label) (hu : 2^n ∣ u) :
    (5975+6561*q,729*u) ∈ rewind n y ↔ RayComponentCore.norm (18881+20736*q,2304*u) (8+n)=y := by
  rw [reverse_iff n _ _ (dvd_mul_of_dvd_right hu 729)]
  have cat (a : Label) (i j : ℕ) : RayComponentCore.norm a (i+j)=RayComponentCore.norm (RayComponentCore.norm a i) j := by
    induction i generalizing a with
    | zero => simp [RayComponentCore.norm]
    | succ i ih => rw [Nat.succ_add,RayComponentCore.norm,ih,RayComponentCore.norm]
  rw [cat,high_eight]

#print axioms high_rewind
#print axioms exact_one
#print axioms exact_many
#print axioms reverse_iff
#print axioms low_eight
#print axioms high_eight
#print axioms low_rewind
end CollatzConjecture.RayClockReverse
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
open RayClockReverse
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

def test (A S : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | n+1,d,k,x =>
    if 9*S < 2^(d+k) then true else
    decide (S < 2^d*3^k) &&
    (decide (x%81 ≠ 8) || decide (9*A-1 ≤ x) || decide (9*S < 2^d*3^k)) &&
    test A S n (d+1) k (2*x) &&
    (if x%3=2 ∧ k≠0 then test A S n (d+1) (k-1) ((2*x-1)/3) else true)

theorem mem_succ (n : ℕ) (a y : Label) :
    a ∈ rewind (n+1) y ↔ ∃ b ∈ predecessors y, a ∈ rewind n b := by
  induction n generalizing a y with
  | zero => simp [rewind]
  | succ n ih =>
    rw [rewind,List.mem_flatMap]
    constructor
    · rintro ⟨u,w,hit⟩
      obtain ⟨b,hb,reach⟩ := (ih _ _).mp w
      exact ⟨b,hb,by rw [rewind];exact List.mem_flatMap.mpr ⟨u,reach,hit⟩⟩
    · rintro ⟨b,hb,w⟩
      rw [rewind,List.mem_flatMap] at w
      obtain ⟨u,hu,reach⟩:=w
      exact ⟨u,(ih _ _).mpr ⟨b,hb,hu⟩,reach⟩

theorem bound {a s A S : ℕ} (hs : s ≤ 9*S)
    (cost : s ≤ S ∨ (a%81=8 ∧ a<9*A-1))
    (n d k x : ℕ) (hit : (a,s) ∈ rewind n (x,2^d*3^k)) :
    2^(d+k) ≤ s ∧ ∀ f, n<f → test A S f d k x ≠ true := by
  induction n generalizing d k x with
  | zero =>
    simp only [rewind,List.mem_singleton,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩
    have h : 2^(d+k) ≤ 2^d*3^k := by
      rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k)
    refine ⟨h,?_⟩
    rintro (_|f) hh
    · omega
    rw [test,if_neg (by omega)]
    simp only [ne_eq,Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  | succ n ih =>
    obtain ⟨b,hb,reach⟩ := (mem_succ _ _ _).mp hit
    simp only [predecessors,List.mem_cons] at hb
    rcases hb with rfl|hb
    · rw [show 2*(2^d*3^k)=2^(d+1)*3^k by ring] at reach
      obtain ⟨h,ihf⟩ := ih (d+1) k (2*x) reach
      rw [show d+1+k=d+k+1 by omega,pow_succ] at h
      refine ⟨by omega,?_⟩
      rintro (_|f) hf
      · omega
      rw [test,if_neg (by omega)]
      simp only [ne_eq,Bool.and_eq_true]
      exact fun he => ihf f (by omega) he.1.2
    · split at hb
      next cond =>
        simp only [List.mem_singleton] at hb
        subst b
        obtain ⟨hx,hdiv⟩ := cond
        cases k with
        | zero =>
          simp only [pow_zero,mul_one] at hdiv
          have cop := (show Nat.Coprime 3 2 by decide).pow_right d
          have dvd:= Nat.dvd_gcd (dvd_refl 3) (Nat.dvd_of_mod_eq_zero hdiv)
          rw [cop.gcd_eq_one] at dvd
          omega
        | succ k =>
          rw [show 2*(2^d*3^(k+1)/3)=2^(d+1)*3^k by
            rw [pow_succ 3,←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0<3)];ring] at reach
          obtain ⟨h,ihf⟩ := ih (d+1) k ((2*x-1)/3) reach
          rw [show d+1+k=d+(k+1) by omega] at h
          refine ⟨h,?_⟩
          rintro (_|f) hf
          · omega
          rw [test,if_neg (by omega),if_pos ⟨hx, Nat.succ_ne_zero k⟩]
          exact fun he => ihf f (by omega) (Bool.and_eq_true_iff.mp he).2
      next => simp at hb
#print axioms bound
end CollatzConjecture.RaySmaller

namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
open RayClockReverse
set_option maxRecDepth 64000
set_option maxHeartbeats 7000000

def actual (p : Label) : Label := (p.1,3^p.2)

def Excludes (A S : ℕ) (C : List Label) : Prop :=
  ∀ a s n : ℕ, 0<a → a<A → a%9=1 → s≤S → 2^n ∣ s →
    RayComponentCore.norm (a,s) n ∉ C.map actual ∧
    RayComponentCore.norm (9*a-1,9*s) n ∉ C.map actual

theorem zero_slope (a n : ℕ) : (RayComponentCore.norm (a,0) n).2 = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [RayComponentCore.norm]
    unfold RayComponentCore.advance
    dsimp
    split <;> apply ih

theorem excludes {A S : ℕ} {C : List Label} (small : S < 2^68)
    (cert : ∀ p ∈ C, test A S 68 0 p.2 p.1 = true) : Excludes A S C := by
  intro a s n ha lt unit hs dvd
  by_cases z : s=0
  · subst s
    constructor
    · intro hit
      obtain ⟨⟨x,k⟩,_,eq⟩:=List.mem_map.mp hit
      have h:=congrArg Prod.snd eq
      simp [actual,zero_slope] at h
    · intro hit
      obtain ⟨⟨x,k⟩,_,eq⟩:=List.mem_map.mp hit
      have h:=congrArg Prod.snd eq
      simp [actual,zero_slope] at h
  have fuel : n<68 := by
    by_contra! high
    have t := (Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.le_of_dvd (by omega : 0<s) dvd)
    omega
  have miss (b t : ℕ) (cap : t ≤ 9*S) (cost : t ≤ S ∨ b%81=8 ∧ b<9*A-1)
      (h : 2^n ∣ t) : RayComponentCore.norm (b,t) n ∉ C.map actual := by
    intro hit
    obtain ⟨⟨x,k⟩,mem,eq⟩:=List.mem_map.mp hit
    have reach : (b,t) ∈ rewind n (x,2^0*3^k) := by
      rw [reverse_iff _ _ _ h, pow_zero, one_mul]
      exact eq.symm
    exact (bound cap cost n 0 k x reach).2 68 fuel (cert _ mem)
  exact ⟨miss _ _ (by omega) (.inl hs) dvd,
    miss _ _ (by omega) (.inr ⟨by omega,by omega⟩) (dvd_mul_of_dvd_right dvd 9)⟩
#print axioms excludes
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def ray : List Label := [(93035751628990827962, 42), (279107254886972483855, 43), (22607687645844771190351, 47), (22607687645844771192817, 47), (67823062937534313582734, 48), (203469188812602940736302, 49), (610407566437808822173298, 50), (1831222699313426466769268, 51), (5493668097940279400276048, 52), (148329038644387543800319997, 55), (4004884043398463682387054725, 58)]

private theorem ray_node_0 : test 1061111159576370514 1247968747541495808 68 0 42 93035751628990827962 = true := by decide +kernel
private theorem ray_node_1 : test 1061111159576370514 1247968747541495808 68 0 43 279107254886972483855 = true := by decide +kernel
private theorem ray_node_2 : test 1061111159576370514 1247968747541495808 68 0 47 22607687645844771190351 = true := by decide +kernel
private theorem ray_node_3 : test 1061111159576370514 1247968747541495808 68 0 47 22607687645844771192817 = true := by decide +kernel
private theorem ray_node_4 : test 1061111159576370514 1247968747541495808 68 0 48 67823062937534313582734 = true := by decide +kernel
private theorem ray_node_5 : test 1061111159576370514 1247968747541495808 68 0 49 203469188812602940736302 = true := by decide +kernel
private theorem ray_node_6 : test 1061111159576370514 1247968747541495808 68 0 50 610407566437808822173298 = true := by decide +kernel
private theorem ray_node_7 : test 1061111159576370514 1247968747541495808 68 0 51 1831222699313426466769268 = true := by decide +kernel
private theorem ray_node_8 : test 1061111159576370514 1247968747541495808 68 0 52 5493668097940279400276048 = true := by decide +kernel
private theorem ray_node_9 : test 1061111159576370514 1247968747541495808 68 0 55 148329038644387543800319997 = true := by decide +kernel
private theorem ray_node_10 : test 1061111159576370514 1247968747541495808 68 0 58 4004884043398463682387054725 = true := by decide +kernel

theorem ray_smaller : Excludes 1061111159576370514 1247968747541495808 ray := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [ray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ray_node_0
  · exact ray_node_1
  · exact ray_node_2
  · exact ray_node_3
  · exact ray_node_4
  · exact ray_node_5
  · exact ray_node_6
  · exact ray_node_7
  · exact ray_node_8
  · exact ray_node_9
  · exact ray_node_10
#print axioms ray_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch4 : List Label := [(895576007511630446849, 45), (2686728022534891340489, 46), (72541656608442066193481, 49), (217624969825326198576281, 50), (217624969825326198580619, 50), (217624969825326198582851, 50), (652874909475978595750766, 51), (1958624728427935787205541, 52), (5875874185283807361750940, 53), (1427837427023965188893440919, 58), (38551610529647060099748979751, 61)]

private theorem branch4_node_0L : test 6052986149742353746 19967499960663932928 67 1 45 1791152015023260893698 = true := by decide +kernel
private theorem branch4_node_0RL : test 6052986149742353746 19967499960663932928 66 2 44 1194101343348840595798 = true := by decide +kernel
private theorem branch4_node_0RRL : test 6052986149742353746 19967499960663932928 65 3 43 796067562232560397198 = true := by decide +kernel
private theorem branch4_node_0RRRLL : test 6052986149742353746 19967499960663932928 63 5 42 1061423416310080529596 = true := by decide +kernel
private theorem branch4_node_0RRRLRLL : test 6052986149742353746 19967499960663932928 61 7 41 1415231221746774039460 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRL : test 6052986149742353746 19967499960663932928 60 8 40 943487481164516026306 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRL : test 6052986149742353746 19967499960663932928 59 9 39 628991654109677350870 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRRLL : test 6052986149742353746 19967499960663932928 57 11 38 838655538812903134492 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRRLRL : test 6052986149742353746 19967499960663932928 56 12 37 559103692541935422994 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRRLRRL : test 6052986149742353746 19967499960663932928 55 13 36 372735795027956948662 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRRLRRR : test 6052986149742353746 19967499960663932928 55 13 35 124245265009318982887 = true := by decide +kernel
private theorem branch4_node_0RRRLRLRRRLRR : test 6052986149742353746 19967499960663932928 56 12 36 186367897513978474331 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLRRRLRRR
private theorem branch4_node_0RRRLRLRRRLR : test 6052986149742353746 19967499960663932928 57 11 37 279551846270967711497 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLRRRLRR
private theorem branch4_node_0RRRLRLRRRL : test 6052986149742353746 19967499960663932928 58 10 38 419327769406451567246 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLRRRLR
private theorem branch4_node_0RRRLRLRRR : test 6052986149742353746 19967499960663932928 59 9 38 209663884703225783623 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch4_node_0RRRLRLRR : test 6052986149742353746 19967499960663932928 60 8 39 314495827054838675435 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLRRR
private theorem branch4_node_0RRRLRLR : test 6052986149742353746 19967499960663932928 61 7 40 471743740582258013153 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLRR
private theorem branch4_node_0RRRLRL : test 6052986149742353746 19967499960663932928 62 6 41 707615610873387019730 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLRLR
private theorem branch4_node_0RRRLR : test 6052986149742353746 19967499960663932928 63 5 41 353807805436693509865 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch4_node_0RRRL : test 6052986149742353746 19967499960663932928 64 4 42 530711708155040264798 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRRLR
private theorem branch4_node_0RRR : test 6052986149742353746 19967499960663932928 65 3 42 265355854077520132399 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch4_node_0RR : test 6052986149742353746 19967499960663932928 66 2 43 398033781116280198599 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RRR
private theorem branch4_node_0R : test 6052986149742353746 19967499960663932928 67 1 44 597050671674420297899 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0RL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0RR
private theorem branch4_node_0 : test 6052986149742353746 19967499960663932928 68 0 45 895576007511630446849 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_0L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_0R
private theorem branch4_node_1L : test 6052986149742353746 19967499960663932928 67 1 46 5373456045069782680978 = true := by decide +kernel
private theorem branch4_node_1RLL : test 6052986149742353746 19967499960663932928 65 3 45 7164608060093043574636 = true := by decide +kernel
private theorem branch4_node_1RLRL : test 6052986149742353746 19967499960663932928 64 4 44 4776405373395362383090 = true := by decide +kernel
private theorem branch4_node_1RLRRL : test 6052986149742353746 19967499960663932928 63 5 43 3184270248930241588726 = true := by decide +kernel
private theorem branch4_node_1RLRRR : test 6052986149742353746 19967499960663932928 63 5 42 1061423416310080529575 = true := by decide +kernel
private theorem branch4_node_1RLRR : test 6052986149742353746 19967499960663932928 64 4 43 1592135124465120794363 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_1RLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_1RLRRR
private theorem branch4_node_1RLR : test 6052986149742353746 19967499960663932928 65 3 44 2388202686697681191545 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_1RLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_1RLRR
private theorem branch4_node_1RL : test 6052986149742353746 19967499960663932928 66 2 45 3582304030046521787318 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_1RLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_1RLR
private theorem branch4_node_1R : test 6052986149742353746 19967499960663932928 67 1 45 1791152015023260893659 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_1RL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch4_node_1 : test 6052986149742353746 19967499960663932928 68 0 46 2686728022534891340489 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch4_node_1L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch4_node_1R
private theorem branch4_node_2 : test 6052986149742353746 19967499960663932928 68 0 49 72541656608442066193481 = true := by decide +kernel
private theorem branch4_node_3 : test 6052986149742353746 19967499960663932928 68 0 50 217624969825326198576281 = true := by decide +kernel
private theorem branch4_node_4 : test 6052986149742353746 19967499960663932928 68 0 50 217624969825326198580619 = true := by decide +kernel
private theorem branch4_node_5 : test 6052986149742353746 19967499960663932928 68 0 50 217624969825326198582851 = true := by decide +kernel
private theorem branch4_node_6 : test 6052986149742353746 19967499960663932928 68 0 51 652874909475978595750766 = true := by decide +kernel
private theorem branch4_node_7 : test 6052986149742353746 19967499960663932928 68 0 52 1958624728427935787205541 = true := by decide +kernel
private theorem branch4_node_8 : test 6052986149742353746 19967499960663932928 68 0 53 5875874185283807361750940 = true := by decide +kernel
private theorem branch4_node_9 : test 6052986149742353746 19967499960663932928 68 0 58 1427837427023965188893440919 = true := by decide +kernel
private theorem branch4_node_10 : test 6052986149742353746 19967499960663932928 68 0 61 38551610529647060099748979751 = true := by decide +kernel

theorem branch4_smaller : Excludes 6052986149742353746 19967499960663932928 branch4 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch4, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch4_node_0
  · exact branch4_node_1
  · exact branch4_node_2
  · exact branch4_node_3
  · exact branch4_node_4
  · exact branch4_node_5
  · exact branch4_node_6
  · exact branch4_node_7
  · exact branch4_node_8
  · exact branch4_node_9
  · exact branch4_node_10
#print axioms branch4_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch13 : List Label := [(7672130714839423206950, 46), (7672130714839423207004, 46), (23016392144518269620878, 47), (621442587901993279759547, 50), (621442587901993279763884, 50), (1864327763705979839298347, 51), (16778949873353818553564779, 53), (16778949873353818553705051, 53), (50336849620061455661097290, 54), (1359094939741659302845614332, 57), (12231854457674933725568981753, 59)]

private theorem branch13_node_0L : test 17284704877615816018 19967499960663932928 67 1 46 15344261429678846413900 = true := by decide +kernel
private theorem branch13_node_0RL : test 17284704877615816018 19967499960663932928 66 2 45 10229507619785897609266 = true := by decide +kernel
private theorem branch13_node_0RRL : test 17284704877615816018 19967499960663932928 65 3 44 6819671746523931739510 = true := by decide +kernel
private theorem branch13_node_0RRRLL : test 17284704877615816018 19967499960663932928 63 5 43 9092895662031908986012 = true := by decide +kernel
private theorem branch13_node_0RRRLR : test 17284704877615816018 19967499960663932928 63 5 42 3030965220677302995337 = true := by decide +kernel
private theorem branch13_node_0RRRL : test 17284704877615816018 19967499960663932928 64 4 43 4546447831015954493006 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_0RRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_0RRRLR
private theorem branch13_node_0RRR : test 17284704877615816018 19967499960663932928 65 3 43 2273223915507977246503 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_0RRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch13_node_0RR : test 17284704877615816018 19967499960663932928 66 2 44 3409835873261965869755 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_0RRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_0RRR
private theorem branch13_node_0R : test 17284704877615816018 19967499960663932928 67 1 45 5114753809892948804633 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_0RL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_0RR
private theorem branch13_node_0 : test 17284704877615816018 19967499960663932928 68 0 46 7672130714839423206950 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_0L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_0R
private theorem branch13_node_1L : test 17284704877615816018 19967499960663932928 67 1 46 15344261429678846414008 = true := by decide +kernel
private theorem branch13_node_1RL : test 17284704877615816018 19967499960663932928 66 2 45 10229507619785897609338 = true := by decide +kernel
private theorem branch13_node_1RRL : test 17284704877615816018 19967499960663932928 65 3 44 6819671746523931739558 = true := by decide +kernel
private theorem branch13_node_1RRRL : test 17284704877615816018 19967499960663932928 64 4 43 4546447831015954493038 = true := by decide +kernel
private theorem branch13_node_1RRRRL : test 17284704877615816018 19967499960663932928 63 5 42 3030965220677302995358 = true := by decide +kernel
private theorem branch13_node_1RRRRRLL : test 17284704877615816018 19967499960663932928 61 7 41 4041286960903070660476 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRL : test 17284704877615816018 19967499960663932928 60 8 40 2694191307268713773650 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRL : test 17284704877615816018 19967499960663932928 59 9 39 1796127538179142515766 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRRLL : test 17284704877615816018 19967499960663932928 57 11 38 2394836717572190021020 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRRLRL : test 17284704877615816018 19967499960663932928 56 12 37 1596557811714793347346 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRRLRRL : test 17284704877615816018 19967499960663932928 55 13 36 1064371874476528898230 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRRLRRR : test 17284704877615816018 19967499960663932928 55 13 35 354790624825509632743 = true := by decide +kernel
private theorem branch13_node_1RRRRRLRRRLRR : test 17284704877615816018 19967499960663932928 56 12 36 532185937238264449115 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLRRRLRRR
private theorem branch13_node_1RRRRRLRRRLR : test 17284704877615816018 19967499960663932928 57 11 37 798278905857396673673 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLRRRLRR
private theorem branch13_node_1RRRRRLRRRL : test 17284704877615816018 19967499960663932928 58 10 38 1197418358786095010510 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLRRRLR
private theorem branch13_node_1RRRRRLRRR : test 17284704877615816018 19967499960663932928 59 9 38 598709179393047505255 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch13_node_1RRRRRLRR : test 17284704877615816018 19967499960663932928 60 8 39 898063769089571257883 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLRRR
private theorem branch13_node_1RRRRRLR : test 17284704877615816018 19967499960663932928 61 7 40 1347095653634356886825 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLRR
private theorem branch13_node_1RRRRRL : test 17284704877615816018 19967499960663932928 62 6 41 2020643480451535330238 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRRLR
private theorem branch13_node_1RRRRR : test 17284704877615816018 19967499960663932928 63 5 41 1010321740225767665119 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch13_node_1RRRR : test 17284704877615816018 19967499960663932928 64 4 42 1515482610338651497679 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRRR
private theorem branch13_node_1RRR : test 17284704877615816018 19967499960663932928 65 3 43 2273223915507977246519 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRRR
private theorem branch13_node_1RR : test 17284704877615816018 19967499960663932928 66 2 44 3409835873261965869779 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RRR
private theorem branch13_node_1R : test 17284704877615816018 19967499960663932928 67 1 45 5114753809892948804669 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1RL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1RR
private theorem branch13_node_1 : test 17284704877615816018 19967499960663932928 68 0 46 7672130714839423207004 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch13_node_1L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch13_node_1R
private theorem branch13_node_2 : test 17284704877615816018 19967499960663932928 68 0 47 23016392144518269620878 = true := by decide +kernel
private theorem branch13_node_3 : test 17284704877615816018 19967499960663932928 68 0 50 621442587901993279759547 = true := by decide +kernel
private theorem branch13_node_4 : test 17284704877615816018 19967499960663932928 68 0 50 621442587901993279763884 = true := by decide +kernel
private theorem branch13_node_5 : test 17284704877615816018 19967499960663932928 68 0 51 1864327763705979839298347 = true := by decide +kernel
private theorem branch13_node_6 : test 17284704877615816018 19967499960663932928 68 0 53 16778949873353818553564779 = true := by decide +kernel
private theorem branch13_node_7 : test 17284704877615816018 19967499960663932928 68 0 53 16778949873353818553705051 = true := by decide +kernel
private theorem branch13_node_8 : test 17284704877615816018 19967499960663932928 68 0 54 50336849620061455661097290 = true := by decide +kernel
private theorem branch13_node_9 : test 17284704877615816018 19967499960663932928 68 0 57 1359094939741659302845614332 = true := by decide +kernel
private theorem branch13_node_10 : test 17284704877615816018 19967499960663932928 68 0 59 12231854457674933725568981753 = true := by decide +kernel

theorem branch13_smaller : Excludes 17284704877615816018 19967499960663932928 branch13 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch13, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch13_node_0
  · exact branch13_node_1
  · exact branch13_node_2
  · exact branch13_node_3
  · exact branch13_node_4
  · exact branch13_node_5
  · exact branch13_node_6
  · exact branch13_node_7
  · exact branch13_node_8
  · exact branch13_node_9
  · exact branch13_node_10
#print axioms branch13_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch5 : List Label := [(1080220551671057552995, 45), (1080220551671057553013, 45), (29165954895118553930954, 48), (87497864685355661791474, 49), (262493594056066985380991, 50), (787480782168200956136279, 51), (7087327039513808605300735, 53), (21261981118541425815499253, 54), (21261981118541425815920069, 54), (191357830066872832341782350, 56), (15499984235416699419559728659, 60)]

private theorem branch5_node_0LL : test 7300954897283849554 19967499960663932928 66 2 45 4320882206684230211980 = true := by decide +kernel
private theorem branch5_node_0LRL : test 7300954897283849554 19967499960663932928 65 3 44 2880588137789486807986 = true := by decide +kernel
private theorem branch5_node_0LRRLL : test 7300954897283849554 19967499960663932928 63 5 43 3840784183719315743980 = true := by decide +kernel
private theorem branch5_node_0LRRLR : test 7300954897283849554 19967499960663932928 63 5 42 1280261394573105247993 = true := by decide +kernel
private theorem branch5_node_0LRRL : test 7300954897283849554 19967499960663932928 64 4 43 1920392091859657871990 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_0LRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_0LRRLR
private theorem branch5_node_0LRR : test 7300954897283849554 19967499960663932928 65 3 43 960196045929828935995 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_0LRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch5_node_0LR : test 7300954897283849554 19967499960663932928 66 2 44 1440294068894743403993 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_0LRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_0LRR
private theorem branch5_node_0L : test 7300954897283849554 19967499960663932928 67 1 45 2160441103342115105990 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_0LL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_0LR
private theorem branch5_node_0 : test 7300954897283849554 19967499960663932928 68 0 45 1080220551671057552995 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_0L⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch5_node_1LL : test 7300954897283849554 19967499960663932928 66 2 45 4320882206684230212052 = true := by decide +kernel
private theorem branch5_node_1LRL : test 7300954897283849554 19967499960663932928 65 3 44 2880588137789486808034 = true := by decide +kernel
private theorem branch5_node_1LRRL : test 7300954897283849554 19967499960663932928 64 4 43 1920392091859657872022 = true := by decide +kernel
private theorem branch5_node_1LRRRL : test 7300954897283849554 19967499960663932928 63 5 42 1280261394573105248014 = true := by decide +kernel
private theorem branch5_node_1LRRRRLL : test 7300954897283849554 19967499960663932928 61 7 41 1707015192764140330684 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRL : test 7300954897283849554 19967499960663932928 60 8 40 1138010128509426887122 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRL : test 7300954897283849554 19967499960663932928 59 9 39 758673419006284591414 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRRLL : test 7300954897283849554 19967499960663932928 57 11 38 1011564558675046121884 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRRLRL : test 7300954897283849554 19967499960663932928 56 12 37 674376372450030747922 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRRLRRL : test 7300954897283849554 19967499960663932928 55 13 36 449584248300020498614 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRRLRRR : test 7300954897283849554 19967499960663932928 55 13 35 149861416100006832871 = true := by decide +kernel
private theorem branch5_node_1LRRRRLRRRLRR : test 7300954897283849554 19967499960663932928 56 12 36 224792124150010249307 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLRRRLRRR
private theorem branch5_node_1LRRRRLRRRLR : test 7300954897283849554 19967499960663932928 57 11 37 337188186225015373961 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLRRRLRR
private theorem branch5_node_1LRRRRLRRRL : test 7300954897283849554 19967499960663932928 58 10 38 505782279337523060942 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLRRRLR
private theorem branch5_node_1LRRRRLRRR : test 7300954897283849554 19967499960663932928 59 9 38 252891139668761530471 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch5_node_1LRRRRLRR : test 7300954897283849554 19967499960663932928 60 8 39 379336709503142295707 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLRRR
private theorem branch5_node_1LRRRRLR : test 7300954897283849554 19967499960663932928 61 7 40 569005064254713443561 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLRR
private theorem branch5_node_1LRRRRL : test 7300954897283849554 19967499960663932928 62 6 41 853507596382070165342 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRRLR
private theorem branch5_node_1LRRRR : test 7300954897283849554 19967499960663932928 63 5 41 426753798191035082671 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch5_node_1LRRR : test 7300954897283849554 19967499960663932928 64 4 42 640130697286552624007 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRRR
private theorem branch5_node_1LRR : test 7300954897283849554 19967499960663932928 65 3 43 960196045929828936011 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRRR
private theorem branch5_node_1LR : test 7300954897283849554 19967499960663932928 66 2 44 1440294068894743404017 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LRR
private theorem branch5_node_1L : test 7300954897283849554 19967499960663932928 67 1 45 2160441103342115106026 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1LL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch5_node_1LR
private theorem branch5_node_1 : test 7300954897283849554 19967499960663932928 68 0 45 1080220551671057553013 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch5_node_1L⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch5_node_2 : test 7300954897283849554 19967499960663932928 68 0 48 29165954895118553930954 = true := by decide +kernel
private theorem branch5_node_3 : test 7300954897283849554 19967499960663932928 68 0 49 87497864685355661791474 = true := by decide +kernel
private theorem branch5_node_4 : test 7300954897283849554 19967499960663932928 68 0 50 262493594056066985380991 = true := by decide +kernel
private theorem branch5_node_5 : test 7300954897283849554 19967499960663932928 68 0 51 787480782168200956136279 = true := by decide +kernel
private theorem branch5_node_6 : test 7300954897283849554 19967499960663932928 68 0 53 7087327039513808605300735 = true := by decide +kernel
private theorem branch5_node_7 : test 7300954897283849554 19967499960663932928 68 0 54 21261981118541425815499253 = true := by decide +kernel
private theorem branch5_node_8 : test 7300954897283849554 19967499960663932928 68 0 54 21261981118541425815920069 = true := by decide +kernel
private theorem branch5_node_9 : test 7300954897283849554 19967499960663932928 68 0 56 191357830066872832341782350 = true := by decide +kernel
private theorem branch5_node_10 : test 7300954897283849554 19967499960663932928 68 0 60 15499984235416699419559728659 = true := by decide +kernel

theorem branch5_smaller : Excludes 7300954897283849554 19967499960663932928 branch5 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch5, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch5_node_0
  · exact branch5_node_1
  · exact branch5_node_2
  · exact branch5_node_3
  · exact branch5_node_4
  · exact branch5_node_5
  · exact branch5_node_6
  · exact branch5_node_7
  · exact branch5_node_8
  · exact branch5_node_9
  · exact branch5_node_10
#print axioms branch5_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch7 : List Label := [(1449509639989911765326, 45), (1449509639989911765344, 45), (117410280839182852990235, 49), (117410280839182852992424, 49), (352230842517548558974865, 50), (1056692527552645676925122, 51), (3170077582657937030755336, 52), (9510232747973811092299034, 53), (9510232747973811092406280, 53), (85592094731764299831602929, 55), (256776284195292899493471290, 56), (6932959673272908286282177603, 59)]

private theorem branch7_node_0L : test 9796892392366841170 19967499960663932928 67 1 45 2899019279979823530652 = true := by decide +kernel
private theorem branch7_node_0RL : test 9796892392366841170 19967499960663932928 66 2 44 1932679519986549020434 = true := by decide +kernel
private theorem branch7_node_0RRLLL : test 9796892392366841170 19967499960663932928 63 5 43 5153812053297464054488 = true := by decide +kernel
private theorem branch7_node_0RRLLR : test 9796892392366841170 19967499960663932928 63 5 42 1717937351099154684829 = true := by decide +kernel
private theorem branch7_node_0RRLL : test 9796892392366841170 19967499960663932928 64 4 43 2576906026648732027244 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_0RRLLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_0RRLLR
private theorem branch7_node_0RRL : test 9796892392366841170 19967499960663932928 65 3 43 1288453013324366013622 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_0RRLL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch7_node_0RRR : test 9796892392366841170 19967499960663932928 65 3 42 429484337774788671207 = true := by decide +kernel
private theorem branch7_node_0RR : test 9796892392366841170 19967499960663932928 66 2 43 644226506662183006811 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_0RRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_0RRR
private theorem branch7_node_0R : test 9796892392366841170 19967499960663932928 67 1 44 966339759993274510217 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_0RL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_0RR
private theorem branch7_node_0 : test 9796892392366841170 19967499960663932928 68 0 45 1449509639989911765326 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_0L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_0R
private theorem branch7_node_1L : test 9796892392366841170 19967499960663932928 67 1 45 2899019279979823530688 = true := by decide +kernel
private theorem branch7_node_1RLLL : test 9796892392366841170 19967499960663932928 64 4 44 7730718079946196081832 = true := by decide +kernel
private theorem branch7_node_1RLLR : test 9796892392366841170 19967499960663932928 64 4 43 2576906026648732027277 = true := by decide +kernel
private theorem branch7_node_1RLL : test 9796892392366841170 19967499960663932928 65 3 44 3865359039973098040916 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RLLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RLLR
private theorem branch7_node_1RL : test 9796892392366841170 19967499960663932928 66 2 44 1932679519986549020458 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RLL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch7_node_1RRLL : test 9796892392366841170 19967499960663932928 64 4 43 2576906026648732027276 = true := by decide +kernel
private theorem branch7_node_1RRLRL : test 9796892392366841170 19967499960663932928 63 5 42 1717937351099154684850 = true := by decide +kernel
private theorem branch7_node_1RRLRRLL : test 9796892392366841170 19967499960663932928 61 7 41 2290583134798872913132 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRL : test 9796892392366841170 19967499960663932928 60 8 40 1527055423199248608754 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRL : test 9796892392366841170 19967499960663932928 59 9 39 1018036948799499072502 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRRLL : test 9796892392366841170 19967499960663932928 57 11 38 1357382598399332096668 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRRLRL : test 9796892392366841170 19967499960663932928 56 12 37 904921732266221397778 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRRLRRL : test 9796892392366841170 19967499960663932928 55 13 36 603281154844147598518 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRRLRRR : test 9796892392366841170 19967499960663932928 55 13 35 201093718281382532839 = true := by decide +kernel
private theorem branch7_node_1RRLRRLRRRLRR : test 9796892392366841170 19967499960663932928 56 12 36 301640577422073799259 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLRRRLRRR
private theorem branch7_node_1RRLRRLRRRLR : test 9796892392366841170 19967499960663932928 57 11 37 452460866133110698889 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLRRRLRR
private theorem branch7_node_1RRLRRLRRRL : test 9796892392366841170 19967499960663932928 58 10 38 678691299199666048334 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLRRRLR
private theorem branch7_node_1RRLRRLRRR : test 9796892392366841170 19967499960663932928 59 9 38 339345649599833024167 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch7_node_1RRLRRLRR : test 9796892392366841170 19967499960663932928 60 8 39 509018474399749536251 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLRRR
private theorem branch7_node_1RRLRRLR : test 9796892392366841170 19967499960663932928 61 7 40 763527711599624304377 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLRR
private theorem branch7_node_1RRLRRL : test 9796892392366841170 19967499960663932928 62 6 41 1145291567399436456566 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRRLR
private theorem branch7_node_1RRLRR : test 9796892392366841170 19967499960663932928 63 5 41 572645783699718228283 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch7_node_1RRLR : test 9796892392366841170 19967499960663932928 64 4 42 858968675549577342425 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLRR
private theorem branch7_node_1RRL : test 9796892392366841170 19967499960663932928 65 3 43 1288453013324366013638 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RRLR
private theorem branch7_node_1RR : test 9796892392366841170 19967499960663932928 66 2 43 644226506662183006819 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch7_node_1R : test 9796892392366841170 19967499960663932928 67 1 44 966339759993274510229 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1RL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1RR
private theorem branch7_node_1 : test 9796892392366841170 19967499960663932928 68 0 45 1449509639989911765344 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch7_node_1L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch7_node_1R
private theorem branch7_node_2 : test 9796892392366841170 19967499960663932928 68 0 49 117410280839182852990235 = true := by decide +kernel
private theorem branch7_node_3 : test 9796892392366841170 19967499960663932928 68 0 49 117410280839182852992424 = true := by decide +kernel
private theorem branch7_node_4 : test 9796892392366841170 19967499960663932928 68 0 50 352230842517548558974865 = true := by decide +kernel
private theorem branch7_node_5 : test 9796892392366841170 19967499960663932928 68 0 51 1056692527552645676925122 = true := by decide +kernel
private theorem branch7_node_6 : test 9796892392366841170 19967499960663932928 68 0 52 3170077582657937030755336 = true := by decide +kernel
private theorem branch7_node_7 : test 9796892392366841170 19967499960663932928 68 0 53 9510232747973811092299034 = true := by decide +kernel
private theorem branch7_node_8 : test 9796892392366841170 19967499960663932928 68 0 53 9510232747973811092406280 = true := by decide +kernel
private theorem branch7_node_9 : test 9796892392366841170 19967499960663932928 68 0 55 85592094731764299831602929 = true := by decide +kernel
private theorem branch7_node_10 : test 9796892392366841170 19967499960663932928 68 0 56 256776284195292899493471290 = true := by decide +kernel
private theorem branch7_node_11 : test 9796892392366841170 19967499960663932928 68 0 59 6932959673272908286282177603 = true := by decide +kernel

theorem branch7_smaller : Excludes 9796892392366841170 19967499960663932928 branch7 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch7, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch7_node_0
  · exact branch7_node_1
  · exact branch7_node_2
  · exact branch7_node_3
  · exact branch7_node_4
  · exact branch7_node_5
  · exact branch7_node_6
  · exact branch7_node_7
  · exact branch7_node_8
  · exact branch7_node_9
  · exact branch7_node_10
  · exact branch7_node_11
#print axioms branch7_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch8 : List Label := [(544718061383112957170, 44), (4902462552448016614471, 46), (397099466748289345768843, 50), (397099466748289345773005, 50), (397099466748289345775413, 50), (1191298400244868037312867, 51), (1191298400244868037319544, 51), (10721685602203812335950121, 53), (10721685602203812335956076, 53), (289485511259502933069315760, 56), (23448326412019737578489934884, 60)]

private theorem branch8_node_0LLL : test 11044861139908336978 19967499960663932928 65 3 44 4357744491064903657360 = true := by decide +kernel
private theorem branch8_node_0LLR : test 11044861139908336978 19967499960663932928 65 3 43 1452581497021634552453 = true := by decide +kernel
private theorem branch8_node_0LL : test 11044861139908336978 19967499960663932928 66 2 44 2178872245532451828680 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0LLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0LLR
private theorem branch8_node_0L : test 11044861139908336978 19967499960663932928 67 1 44 1089436122766225914340 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0LL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_0RLL : test 11044861139908336978 19967499960663932928 65 3 43 1452581497021634552452 = true := by decide +kernel
private theorem branch8_node_0RLRLL : test 11044861139908336978 19967499960663932928 63 5 42 1936775329362179403268 = true := by decide +kernel
private theorem branch8_node_0RLRLRLL : test 11044861139908336978 19967499960663932928 61 7 41 2582367105816239204356 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRL : test 11044861139908336978 19967499960663932928 60 8 40 1721578070544159469570 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRL : test 11044861139908336978 19967499960663932928 59 9 39 1147718713696106313046 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRRLL : test 11044861139908336978 19967499960663932928 57 11 38 1530291618261475084060 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRRLRL : test 11044861139908336978 19967499960663932928 56 12 37 1020194412174316722706 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRRLRRL : test 11044861139908336978 19967499960663932928 55 13 36 680129608116211148470 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRRLRRR : test 11044861139908336978 19967499960663932928 55 13 35 226709869372070382823 = true := by decide +kernel
private theorem branch8_node_0RLRLRLRRRLRR : test 11044861139908336978 19967499960663932928 56 12 36 340064804058105574235 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLRRRLRRR
private theorem branch8_node_0RLRLRLRRRLR : test 11044861139908336978 19967499960663932928 57 11 37 510097206087158361353 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLRRRLRR
private theorem branch8_node_0RLRLRLRRRL : test 11044861139908336978 19967499960663932928 58 10 38 765145809130737542030 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLRRRLR
private theorem branch8_node_0RLRLRLRRR : test 11044861139908336978 19967499960663932928 59 9 38 382572904565368771015 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_0RLRLRLRR : test 11044861139908336978 19967499960663932928 60 8 39 573859356848053156523 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLRRR
private theorem branch8_node_0RLRLRLR : test 11044861139908336978 19967499960663932928 61 7 40 860789035272079734785 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLRR
private theorem branch8_node_0RLRLRL : test 11044861139908336978 19967499960663932928 62 6 41 1291183552908119602178 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLRLR
private theorem branch8_node_0RLRLR : test 11044861139908336978 19967499960663932928 63 5 41 645591776454059801089 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_0RLRL : test 11044861139908336978 19967499960663932928 64 4 42 968387664681089701634 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLRLR
private theorem branch8_node_0RLR : test 11044861139908336978 19967499960663932928 65 3 42 484193832340544850817 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_0RL : test 11044861139908336978 19967499960663932928 66 2 43 726290748510817276226 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0RLR
private theorem branch8_node_0R : test 11044861139908336978 19967499960663932928 67 1 43 363145374255408638113 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0RL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_0 : test 11044861139908336978 19967499960663932928 68 0 44 544718061383112957170 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_0L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_0R
private theorem branch8_node_1LL : test 11044861139908336978 19967499960663932928 66 2 46 19609850209792066457884 = true := by decide +kernel
private theorem branch8_node_1LRL : test 11044861139908336978 19967499960663932928 65 3 45 13073233473194710971922 = true := by decide +kernel
private theorem branch8_node_1LRRL : test 11044861139908336978 19967499960663932928 64 4 44 8715488982129807314614 = true := by decide +kernel
private theorem branch8_node_1LRRRL : test 11044861139908336978 19967499960663932928 63 5 43 5810325988086538209742 = true := by decide +kernel
private theorem branch8_node_1LRRRR : test 11044861139908336978 19967499960663932928 63 5 42 1936775329362179403247 = true := by decide +kernel
private theorem branch8_node_1LRRR : test 11044861139908336978 19967499960663932928 64 4 43 2905162994043269104871 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_1LRRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_1LRRRR
private theorem branch8_node_1LRR : test 11044861139908336978 19967499960663932928 65 3 44 4357744491064903657307 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_1LRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_1LRRR
private theorem branch8_node_1LR : test 11044861139908336978 19967499960663932928 66 2 45 6536616736597355485961 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_1LRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_1LRR
private theorem branch8_node_1L : test 11044861139908336978 19967499960663932928 67 1 46 9804925104896033228942 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_1LL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch8_node_1LR
private theorem branch8_node_1 : test 11044861139908336978 19967499960663932928 68 0 46 4902462552448016614471 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch8_node_1L⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch8_node_2 : test 11044861139908336978 19967499960663932928 68 0 50 397099466748289345768843 = true := by decide +kernel
private theorem branch8_node_3 : test 11044861139908336978 19967499960663932928 68 0 50 397099466748289345773005 = true := by decide +kernel
private theorem branch8_node_4 : test 11044861139908336978 19967499960663932928 68 0 50 397099466748289345775413 = true := by decide +kernel
private theorem branch8_node_5 : test 11044861139908336978 19967499960663932928 68 0 51 1191298400244868037312867 = true := by decide +kernel
private theorem branch8_node_6 : test 11044861139908336978 19967499960663932928 68 0 51 1191298400244868037319544 = true := by decide +kernel
private theorem branch8_node_7 : test 11044861139908336978 19967499960663932928 68 0 53 10721685602203812335950121 = true := by decide +kernel
private theorem branch8_node_8 : test 11044861139908336978 19967499960663932928 68 0 53 10721685602203812335956076 = true := by decide +kernel
private theorem branch8_node_9 : test 11044861139908336978 19967499960663932928 68 0 56 289485511259502933069315760 = true := by decide +kernel
private theorem branch8_node_10 : test 11044861139908336978 19967499960663932928 68 0 60 23448326412019737578489934884 = true := by decide +kernel

theorem branch8_smaller : Excludes 11044861139908336978 19967499960663932928 branch8 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch8, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch8_node_0
  · exact branch8_node_1
  · exact branch8_node_2
  · exact branch8_node_3
  · exact branch8_node_4
  · exact branch8_node_5
  · exact branch8_node_6
  · exact branch8_node_7
  · exact branch8_node_8
  · exact branch8_node_9
  · exact branch8_node_10
#print axioms branch8_smaller
end CollatzConjecture.RaySmaller
namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label)
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

def branch9 : List Label := [(1818798728308765977656, 45), (1818798728308765977674, 45), (49107565664336681396794, 48), (147322696993010044188995, 49), (1325904272937090397720660, 51), (3977712818811271193121866, 52), (3977712818811271193141897, 52), (11933138456433813579398624, 53), (35799415369301440738517611, 54), (107398246107904322215053410, 55), (107398246107904322215499243, 55), (26097773804220750298133336959, 60)]

private theorem branch9_node_0LLL : test 12292829887449832786 19967499960663932928 65 3 45 14550389826470127821248 = true := by decide +kernel
private theorem branch9_node_0LLR : test 12292829887449832786 19967499960663932928 65 3 44 4850129942156709273749 = true := by decide +kernel
private theorem branch9_node_0LL : test 12292829887449832786 19967499960663932928 66 2 45 7275194913235063910624 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0LLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_0LLR
private theorem branch9_node_0L : test 12292829887449832786 19967499960663932928 67 1 45 3637597456617531955312 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0LL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_0RLL : test 12292829887449832786 19967499960663932928 65 3 44 4850129942156709273748 = true := by decide +kernel
private theorem branch9_node_0RLRLL : test 12292829887449832786 19967499960663932928 63 5 43 6466839922875612364996 = true := by decide +kernel
private theorem branch9_node_0RLRLR : test 12292829887449832786 19967499960663932928 63 5 42 2155613307625204121665 = true := by decide +kernel
private theorem branch9_node_0RLRL : test 12292829887449832786 19967499960663932928 64 4 43 3233419961437806182498 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0RLRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_0RLRLR
private theorem branch9_node_0RLR : test 12292829887449832786 19967499960663932928 65 3 43 1616709980718903091249 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0RLRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_0RL : test 12292829887449832786 19967499960663932928 66 2 44 2425064971078354636874 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0RLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_0RLR
private theorem branch9_node_0R : test 12292829887449832786 19967499960663932928 67 1 44 1212532485539177318437 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0RL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_0 : test 12292829887449832786 19967499960663932928 68 0 45 1818798728308765977656 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_0L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_0R
private theorem branch9_node_1LLL : test 12292829887449832786 19967499960663932928 65 3 45 14550389826470127821392 = true := by decide +kernel
private theorem branch9_node_1LLRL : test 12292829887449832786 19967499960663932928 64 4 44 9700259884313418547594 = true := by decide +kernel
private theorem branch9_node_1LLRR : test 12292829887449832786 19967499960663932928 64 4 43 3233419961437806182531 = true := by decide +kernel
private theorem branch9_node_1LLR : test 12292829887449832786 19967499960663932928 65 3 44 4850129942156709273797 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1LLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1LLRR
private theorem branch9_node_1LL : test 12292829887449832786 19967499960663932928 66 2 45 7275194913235063910696 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1LLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1LLR
private theorem branch9_node_1L : test 12292829887449832786 19967499960663932928 67 1 45 3637597456617531955348 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1LL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_1RLL : test 12292829887449832786 19967499960663932928 65 3 44 4850129942156709273796 = true := by decide +kernel
private theorem branch9_node_1RLRL : test 12292829887449832786 19967499960663932928 64 4 43 3233419961437806182530 = true := by decide +kernel
private theorem branch9_node_1RLRRL : test 12292829887449832786 19967499960663932928 63 5 42 2155613307625204121686 = true := by decide +kernel
private theorem branch9_node_1RLRRRLL : test 12292829887449832786 19967499960663932928 61 7 41 2874151076833605495580 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRL : test 12292829887449832786 19967499960663932928 60 8 40 1916100717889070330386 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRL : test 12292829887449832786 19967499960663932928 59 9 39 1277400478592713553590 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRRLL : test 12292829887449832786 19967499960663932928 57 11 38 1703200638123618071452 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRRLRL : test 12292829887449832786 19967499960663932928 56 12 37 1135467092082412047634 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRRLRRL : test 12292829887449832786 19967499960663932928 55 13 36 756978061388274698422 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRRLRRR : test 12292829887449832786 19967499960663932928 55 13 35 252326020462758232807 = true := by decide +kernel
private theorem branch9_node_1RLRRRLRRRLRR : test 12292829887449832786 19967499960663932928 56 12 36 378489030694137349211 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLRRRLRRR
private theorem branch9_node_1RLRRRLRRRLR : test 12292829887449832786 19967499960663932928 57 11 37 567733546041206023817 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLRRRLRR
private theorem branch9_node_1RLRRRLRRRL : test 12292829887449832786 19967499960663932928 58 10 38 851600319061809035726 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLRRRLR
private theorem branch9_node_1RLRRRLRRR : test 12292829887449832786 19967499960663932928 59 9 38 425800159530904517863 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_1RLRRRLRR : test 12292829887449832786 19967499960663932928 60 8 39 638700239296356776795 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLRRR
private theorem branch9_node_1RLRRRLR : test 12292829887449832786 19967499960663932928 61 7 40 958050358944535165193 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLRR
private theorem branch9_node_1RLRRRL : test 12292829887449832786 19967499960663932928 62 6 41 1437075538416802747790 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRRLR
private theorem branch9_node_1RLRRR : test 12292829887449832786 19967499960663932928 63 5 41 718537769208401373895 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRRL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_1RLRR : test 12292829887449832786 19967499960663932928 64 4 42 1077806653812602060843 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRRR
private theorem branch9_node_1RLR : test 12292829887449832786 19967499960663932928 65 3 43 1616709980718903091265 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLRL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLRR
private theorem branch9_node_1RL : test 12292829887449832786 19967499960663932928 66 2 44 2425064971078354636898 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RLL⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1RLR
private theorem branch9_node_1R : test 12292829887449832786 19967499960663932928 67 1 44 1212532485539177318449 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1RL⟩, ?_⟩
  rw [if_neg (by decide +kernel)]
private theorem branch9_node_1 : test 12292829887449832786 19967499960663932928 68 0 45 1818798728308765977674 = true := by
  rw [test, if_neg (by decide +kernel), Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, branch9_node_1L⟩, ?_⟩
  rw [if_pos (by decide +kernel)]
  exact branch9_node_1R
private theorem branch9_node_2 : test 12292829887449832786 19967499960663932928 68 0 48 49107565664336681396794 = true := by decide +kernel
private theorem branch9_node_3 : test 12292829887449832786 19967499960663932928 68 0 49 147322696993010044188995 = true := by decide +kernel
private theorem branch9_node_4 : test 12292829887449832786 19967499960663932928 68 0 51 1325904272937090397720660 = true := by decide +kernel
private theorem branch9_node_5 : test 12292829887449832786 19967499960663932928 68 0 52 3977712818811271193121866 = true := by decide +kernel
private theorem branch9_node_6 : test 12292829887449832786 19967499960663932928 68 0 52 3977712818811271193141897 = true := by decide +kernel
private theorem branch9_node_7 : test 12292829887449832786 19967499960663932928 68 0 53 11933138456433813579398624 = true := by decide +kernel
private theorem branch9_node_8 : test 12292829887449832786 19967499960663932928 68 0 54 35799415369301440738517611 = true := by decide +kernel
private theorem branch9_node_9 : test 12292829887449832786 19967499960663932928 68 0 55 107398246107904322215053410 = true := by decide +kernel
private theorem branch9_node_10 : test 12292829887449832786 19967499960663932928 68 0 55 107398246107904322215499243 = true := by decide +kernel
private theorem branch9_node_11 : test 12292829887449832786 19967499960663932928 68 0 60 26097773804220750298133336959 = true := by decide +kernel

theorem branch9_smaller : Excludes 12292829887449832786 19967499960663932928 branch9 := by
  apply excludes (by decide +kernel)
  intro p mem
  simp only [branch9, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch9_node_0
  · exact branch9_node_1
  · exact branch9_node_2
  · exact branch9_node_3
  · exact branch9_node_4
  · exact branch9_node_5
  · exact branch9_node_6
  · exact branch9_node_7
  · exact branch9_node_8
  · exact branch9_node_9
  · exact branch9_node_10
  · exact branch9_node_11
#print axioms branch9_smaller
end CollatzConjecture.RaySmaller

namespace CollatzConjecture.RaySmaller
open RayComponentCore (Label Edge link)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
set_option maxHeartbeats 30000000

def B (r m d : ℕ) : Form :=
  ⟨3262650918149458 + 4874877920083968 * (217+256*r),
   4874877920083968 * 256*m,30+d⟩

def entry (b : Form) (d i j offset : ℕ) : Form :=
  let s := 2^(i+d)*3^j
  ⟨s*b.a/b.s+offset,s,i+d⟩

def links (b : Form) (d : ℕ) (extra : Bool) : List Form :=
  [entry b d 48 26 126652978,
   entry b d 49 24 42126130,
   entry b d 69 12 55089676,
   entry b d 70 12 158971366,
   entry b d 71 11 64442794,
   entry b d 72 11 170380834,
   entry b d 80 6 93885231,
   entry b d 82 5 234594264,
   entry b d 83 4 175528524,
   entry b d 86 2 187919092] ++
   (if extra then [entry b d 82 5 213088728] else [])

/-- Concrete upper label set, indexed by pairs (intercept, ternary exponent). -/
def tops (b : Form) (d : ℕ) (extra : Bool) : List Label :=
  (link b).2 :: ((links b d extra).flatMap fun f => [(link f).1,(link f).2])

def shape (b : Form) (d : ℕ) (extra : Bool) (C : List Label) : Bool :=
  let T := tops b d extra
  let U := C.map actual
  (T.all fun p => U.contains p) && (U.all fun p => T.contains p) &&
    !(U.contains (link b).1)

def Boundary (b : Form) (d : ℕ) (extra : Bool) (C : List Label) : Prop :=
  shape b d extra C = true ∧ Excludes b.a b.s C

theorem miss {b : Form} {d : ℕ} {extra : Bool} {C : List Label}
    (tested : Boundary b d extra C) (f : Form) (hp : 0 < f.a) (ha : f.a < b.a)
    (hu : f.a%9=1) (hs : f.s ≤ b.s) (he : 2^f.e ∣ f.s) :
    (link f).1 ∉ tops b d extra ∧ (link f).2 ∉ tops b d extra := by
  have sub : ∀ p ∈ tops b d extra, p ∈ C.map actual := by
    have h := tested.1
    simp only [shape, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    exact h.1.1
  have both := tested.2 _ _ _ hp ha hu hs he
  exact ⟨fun mem => both.1 (sub _ mem), fun mem => both.2 (sub _ mem)⟩

theorem ray_boundary : Boundary (B 0 1 0) 0 false ray :=
  ⟨by decide +kernel, ray_smaller⟩
#print axioms ray_boundary

theorem branch4_boundary : Boundary (B 4 16 4) 4 false branch4 :=
  ⟨by decide +kernel, branch4_smaller⟩
#print axioms branch4_boundary

theorem branch13_boundary : Boundary (B 13 16 4) 4 false branch13 :=
  ⟨by decide +kernel, branch13_smaller⟩
#print axioms branch13_boundary

theorem branch5_boundary : Boundary (B 5 16 4) 4 false branch5 :=
  ⟨by decide +kernel, branch5_smaller⟩
#print axioms branch5_boundary

theorem branch7_boundary : Boundary (B 7 16 4) 4 true branch7 :=
  ⟨by decide +kernel, branch7_smaller⟩
#print axioms branch7_boundary

theorem branch8_boundary : Boundary (B 8 16 4) 4 false branch8 :=
  ⟨by decide +kernel, branch8_smaller⟩
#print axioms branch8_boundary

theorem branch9_boundary : Boundary (B 9 16 4) 4 true branch9 :=
  ⟨by decide +kernel, branch9_smaller⟩
#print axioms branch9_boundary

#print axioms miss
end CollatzConjecture.RaySmaller
