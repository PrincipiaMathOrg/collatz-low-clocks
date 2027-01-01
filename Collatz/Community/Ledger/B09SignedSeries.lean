import Collatz.Community.Ledger.B09QuarterRay

namespace CollatzConjecture.B09ExtraRay
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem transport (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) :
    Q P (a+2^k*m*t) ↔ (P (x+y*t) ↔ P (u+v*t)) := by
  unfold Q
  rw [show 9*(a+2^k*m*t)-1=9*a-1+2^k*(9*m)*t by
        rw [Nat.mul_add,show 9*(2^k*m*t)=2^k*(9*m)*t by ring]; omega,
      nf inv k a m x y t data.1,nf inv k (9*a-1) (9*m) u v t data.2]

private theorem link {B : ℕ} (paid : Paid P B) (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) (bot : Bottom (a+2^k*m*t)) (lt : a+2^k*m*t<B) :
    P (x+y*t) ↔ P (u+v*t) :=
  (transport inv t a k m x y u v data pos).mp (paid _ (by omega) bot lt)


private theorem loop (n r d : ℕ) (pos : 2≤r) (dig : d=5 ∨ d=7 ∨ d=10) :
    P (8^n*r-d) ↔ P (9^n*r-d) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*r) (by omega))
    rw [show 8^n*(9*r)=9*(8^n*r) by ring]
    have h : 2≤8^n*r := le_trans pos (Nat.le_mul_of_pos_left r (by positivity))
    obtain ⟨u,hu⟩ : ∃ u, 8^n*r=u+2 := ⟨8^n*r-2,by omega⟩
    rw [hu]
    rcases dig with rfl | rfl | rfl
    · rw [show 8*(u+2)-5=11+2^3*1*u by omega,nf inv 3 11 1 13 9 u (by decide +kernel)]
      rw [show 9*(u+2)-5=13+9*u by omega]
    · rw [show 8*(u+2)-7=9+2^3*1*u by omega,nf inv 3 9 1 11 9 u (by decide +kernel)]
      rw [show 9*(u+2)-7=11+9*u by omega]
    · rw [show 8*(u+2)-10=6+2^3*1*u by omega,nf inv 3 6 1 8 9 u (by decide +kernel)]
      rw [show 9*(u+2)-10=8+9*u by omega]

private theorem from44 {B t n S : ℕ} (paid : Paid P B) (res : t%8=5)
    (cost : S*(8^9*(8^n*t))≤B) (k m l q d : ℕ)
    (dig : d=5 ∨ d=7 ∨ d=10)
    (data : norm k (2^k*m-44) m = (3^l-1,3^l) ∧
      norm k (9*(2^k*m-44)-1) (9*m) = (q-d,q))
    (bd : 44<2^k*m ∧ 2^k*m≤S*8^9 ∧ 2^k*m%288=0 ∧
      19≤l ∧ 162*2^l≤S*8^9 ∧ d≤q) :
    P (q*(9^n*t)-d) ↔ P 1 := by
  have ht : 0<t := by omega
  have hs : 0<8^n*t := by positivity
  obtain ⟨u,hu⟩ : ∃ u, 8^n*t=1+u := ⟨8^n*t-1,by omega⟩
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := bd
  have small : 2^k*m*(8^n*t)≤B := (Nat.mul_le_mul_right _ h1).trans
    (by rw [Nat.mul_assoc];exact cost)
  have price : 162*(2^(l+3*n)*t)≤B := by
    rw [pow_add,pow_mul,show (2:ℕ)^3=8 by decide,Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h4).trans (by rw [Nat.mul_assoc];exact cost)
  have ray := B09Ray.ray inv paid res (by omega : 19≤l+3*n) price
  rw [pow_add,pow_mul,show (2:ℕ)^3=8 by decide,Nat.mul_assoc,
    shortcutLabel_two_pow_mul_sub_one inv] at ray
  have bound : 2^k*m-44+2^k*m*u<B := by
    rw [hu,Nat.mul_add,Nat.mul_one] at small
    omega
  have bot : Bottom (2^k*m-44+2^k*m*u) := by
    refine Or.inr (Or.inl ?_)
    rw [Nat.add_mod,Nat.mul_mod (2^k*m) u,h2,zero_mul,Nat.zero_mod]
    omega
  have h := link inv paid u (2^k*m-44) k m (3^l-1) (3^l) (q-d) q data
    (by omega) bot bound
  rw [hu,Nat.mul_add,Nat.mul_one,show 3^l+3^l*u-1=3^l-1+3^l*u by
    have : 0<3^l := by positivity
    omega] at ray
  have hq : 2≤q*t := le_trans (by omega : 2≤q) (Nat.le_mul_of_pos_right q ht)
  rw [show q*(9^n*t)=9^n*(q*t) by ring, ←loop inv n (q*t) d hq dig,
      show 8^n*(q*t)=q*(8^n*t) by ring, hu, Nat.mul_add, Nat.mul_one,
      show q+q*u-d=q-d+q*u by omega]
  exact h.symm.trans ray

theorem extra {B t h : ℕ} (paid : Paid P B) (res : t%8=5)
    (large : 9≤h) (cost : 41*(8^h*t)≤B) :
    (P (9^h*t-7) ↔ P 1) ∧ (P (9^h*t-10) ↔ P 1) ∧
    (P (3*(9^h*t)-10) ↔ P 1) ∧ (P (9^h*t-5) ↔ P 1) ∧
    (P (3*(9^h*t)-7) ↔ P 1) := by
  obtain ⟨n,rfl⟩ : ∃ n, h=9+n := ⟨h-9,by omega⟩
  rw [pow_add,Nat.mul_assoc] at cost
  rw [pow_add,Nat.mul_assoc,←Nat.mul_assoc 3 (9^9)]
  exact ⟨from44 inv paid res cost 26 27 23 (9^9) 7 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 27 9 23 (9^9) 10 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 27 27 24 (3*9^9) 10 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 28 9 24 (9^9) 5 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 29 9 25 (3*9^9) 7 (by decide) (by decide +kernel) (by decide)⟩

/-- Lower the exponent of the final expansion before applying the same three rows. -/
theorem shifted {B t h : ℕ} (paid : Paid P B) (res : t%8=5)
    (large : 9≤h) (cost : 216*(8^h*t)≤B) :
    (P (3*(9^h*t)-5) ↔ P 1) ∧ (P (9*(9^h*t)-7) ↔ P 1) ∧
    (P (27*(9^h*t)-10) ↔ P 1) := by
  obtain ⟨n,rfl⟩ : ∃ n, h=9+n := ⟨h-9,by omega⟩
  rw [pow_add,Nat.mul_assoc] at cost
  rw [pow_add,Nat.mul_assoc,←Nat.mul_assoc 3 (9^9),
      ←Nat.mul_assoc 9 (9^9),←Nat.mul_assoc 27 (9^9)]
  exact ⟨from44 inv paid res cost 28 27 25 (3*9^9) 5 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 29 27 26 (9*9^9) 7 (by decide) (by decide +kernel) (by decide),
    from44 inv paid res cost 30 27 27 (27*9^9) 10 (by decide) (by decide +kernel) (by decide)⟩

#print axioms extra
#print axioms shifted
end CollatzConjecture.B09ExtraRay

/-!
Four progressions at depth five. Two earlier comparisons move the
predecessor of the signed output to the cycle through -17. Its length
eleven permits a shorter signed expansion and a second use of the fork.
-/
namespace CollatzConjecture.B09SignedSeries
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

/- The two terminal forks. -/

private theorem terminal61 {B : ℕ} (res : B%16=7)
    (a : P (B-5) ↔ P 1) (b : P (3*B-7) ↔ P 1) : P (27*B-61) ↔ P 1 := by
  obtain ⟨v,e⟩ : ∃ v, B=7+16*v := ⟨B/16,by omega⟩
  rw [show B-5=2+2^4*1*v by omega,nf inv 4 2 1 2 9 v (by decide +kernel)] at a
  rw [show 3*B-7=14+2^4*3*v by omega,nf inv 4 14 3 26 81 v (by decide +kernel)] at b
  rw [show 27*B-61=128+2^4*27*v by omega,nf inv 4 128 27 8 27 v (by decide +kernel),
      show 8+27*v=3*(3+9*v)-1 by omega]
  rcases B09Transfer.fork inv (w:=3+9*v) (by omega) with l|r
  · rw [l,show 3+9*v-1=2+9*v by omega];exact a
  · rw [r,show 9*(3+9*v)-1=26+81*v by omega];exact b

private theorem terminal37 {B : ℕ} (res : B%16=15)
    (a : P (B-5) ↔ P 1) (b : P (3*B-7) ↔ P 1) (c : P (9*B-10) ↔ P 1) :
    P (27*B-37) ↔ P 1 := by
  obtain ⟨v,e⟩ : ∃ v, B=15+16*v := ⟨B/16,by omega⟩
  rw [show B-5=10+2^4*1*v by omega,nf inv 4 10 1 2 3 v (by decide +kernel)] at a
  rw [show 3*B-7=38+2^4*3*v by omega,nf inv 4 38 3 22 27 v (by decide +kernel)] at b
  rw [show 9*B-10=125+2^4*9*v by omega,nf inv 4 125 9 71 81 v (by decide +kernel)] at c
  rw [show 27*B-37=368+2^4*27*v by omega,nf inv 4 368 27 23 27 v (by decide +kernel),
      show 23+27*v=3*(8+9*v)-1 by omega]
  rcases B09Transfer.fork inv (w:=8+9*v) (by omega) with l|r
  · rw [l,inv (8+9*v-1)]
    by_cases par : v%2=0
    · have eq : shortcutStep (8+9*v-1)=shortcutStep (22+27*v) := by
        simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
      rw [eq,←inv (22+27*v)];exact b
    · have eq : shortcutStep (8+9*v-1)=shortcutStep (2+3*v) := by
        simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
      rw [eq,←inv (2+3*v)];exact a
  · rw [r,show 9*(8+9*v)-1=71+81*v by omega];exact c

/- The three-step and eleven-step transports. -/

private theorem loop7 (h a : ℕ) (ha : 0<a) : P (8^h*a-7) ↔ P (9^h*a-7) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^h*(9*a)=9*(8^h*a) by ring]
    have pos : 0<8^h*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^h*a=t+1 := ⟨8^h*a-1,by omega⟩
    rw [ht,show 8*(t+1)-7=1+2^3*1*t by omega,
        nf inv 3 1 1 2 9 t (by decide +kernel),show 9*(t+1)-7=2+9*t by omega]

private theorem loop17 (k a : ℕ) (ha : 0<a) :
    P (2048^k*a-17) ↔ P (2187^k*a-17) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (2187*a) (by omega))
    rw [show 2048^k*(2187*a)=2187*(2048^k*a) by ring]
    have pos : 0<2048^k*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 2048^k*a=t+1 := ⟨2048^k*a-1,by omega⟩
    rw [ht,show 2048*(t+1)-17=2031+2^11*1*t by omega,
        nf inv 11 2031 1 2170 2187 t (by decide +kernel),
        show 2187*(t+1)-17=2170+2187*t by omega]

private theorem roll (k s e t : ℕ) (ht : 0<t) :
    P (2^(11*k+s)*(3^e*t)-17) ↔ P (2^s*(3^(7*k+e)*t)-17) := by
  rw [pow_add,pow_mul,show (2:ℕ)^11=2048 by decide,Nat.mul_assoc,
      loop17 inv k (2^s*(3^e*t)) (by positivity),pow_add,pow_mul,
      show (3:ℕ)^7=2187 by decide,
      show 2187^k*(2^s*(3^e*t))=2^s*(2187^k*3^e*t) by ring]

private theorem toNear {h t w : ℕ} (out : 8*w+5=81*(9^h*t)) (ht : 0<t) :
    P (w-1) ↔ P (32*(8^h*t)-7) := by
  rw [show 32*(8^h*t)=8^h*(32*t) by ring,loop7 inv h (32*t) (by positivity),
      show 9^h*(32*t)=32*(9^h*t) by ring]
  have pos : 0<9^h*t := by positivity
  obtain ⟨a,ha⟩ : ∃ a, 9^h*t=1+a := ⟨9^h*t-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, w=3*v+2 := ⟨w/3,by omega⟩
  rw [show 32*(9^h*t)-7=25+2^5*1*a by omega,
      nf inv 5 25 1 22 27 a (by decide +kernel),show 22+27*a=2+2^3*1*v by omega,
      nf inv 3 2 1 1 3 v (by decide +kernel),show w-1=1+3*v by omega]

/- The earlier rows d = 3W-5 and f = 24X-5, with X = 32Y. -/

omit inv in
private theorem indexY {Y d : ℕ} (ed : 2097152*Y=2187*d+17623) :
    ∃ v, Y=1268+2187*v := by
  have h : 2097152*Y ≡ 2097152*1268 [MOD 2187] := by
    rw [ed,Nat.add_comm (2187*d),Nat.ModEq,
        Nat.add_mul_mod_self_left]
  have he : Y ≡ 1268 [MOD 2187] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 2187 2097152) h
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt (by decide : 1268<2187)] at he
  exact ⟨Y/2187,by rw [←he]; exact (Nat.mod_add_div Y 2187).symm⟩

private theorem dRow {Y d : ℕ} (ed : 2097152*Y=2187*d+17623)
    (row : Q P d) : P (1024*Y-7) ↔ P (2187*Y-17) := by
  obtain ⟨v,e⟩ := indexY ed
  unfold Q at row
  rw [show 9*d-1=10943090+2^21*9*v by omega,
      show d=1215899+2^11*1024*v by omega,
      nf inv 11 1215899 1024 1298425 2239488 v (by decide +kernel),
      nf inv 21 10943090 9 2773099 4782969 v (by decide +kernel)] at row
  rw [show 1024*Y-7=1298425+2239488*v by omega,
      show 2187*Y-17=2773099+4782969*v by omega]
  exact row

private theorem fRow {Y : ℕ} (pos : 0<Y) (row : Q P (768*Y-5)) :
    P (1024*Y-7) ↔ P (2592*Y-17) := by
  obtain ⟨v,e⟩ : ∃ v, Y=1+v := ⟨Y-1,by omega⟩
  unfold Q at row
  rw [show 9*(768*Y-5)-1=6866+2^3*864*v by omega,
      show 768*Y-5=763+2^1*384*v by omega,
      nf inv 1 763 384 1145 1152 v (by decide +kernel),
      nf inv 3 6866 864 2575 2592 v (by decide +kernel)] at row
  rw [show 1024*Y-7=1017+2^3*128*v by omega,
      nf inv 3 1017 128 1145 1152 v (by decide +kernel),
      show 2592*Y-17=2575+2592*v by omega]
  exact row

private theorem rows {j q Y : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (eq : 2097152*Y=6561*(48341+59049*j)+6688) :
    (P (1024*Y-7) ↔ P (2187*Y-17)) ∧ (P (1024*Y-7) ↔ P (2592*Y-17)) := by
  let d := 3*(48341+59049*j)-5
  have ed : 2097152*Y=2187*d+17623 := by
    rw [eq];unfold d;clear * - j;omega
  obtain ⟨v,ev⟩ := indexY ed
  have bd : Bottom d := by
    refine Or.inl ?_
    have tri : q%3=1 := by
      have m := congrArg (fun x : ℕ => x%3) scale
      change (48341+59049*j)%3=(32*q)%3 at m
      rw [Nat.add_mod,Nat.mul_mod 59049,Nat.mul_mod 32] at m
      norm_num at m
      clear * - m;omega
    unfold d
    rw [scale,show 3*(32*q)-5=91+144*(2*(q/3)) by clear * - tri;omega,Nat.add_mul_mod_self_left]
  have bf : Bottom (768*Y-5) := by
    refine Or.inl ?_
    rw [show 768*Y-5=91+144*(6762+11664*v) by clear * - ev;omega,Nat.add_mul_mod_self_left]
  have pos : 0<Y := by clear * - ev;omega
  have price : 768*Y-5 < b9 j := by
    apply lt_of_le_of_lt (Nat.sub_le _ _)
    unfold b9
    linarith only [eq,Nat.zero_le j]
  exact ⟨dRow inv ed (paid _ (by unfold d;clear * - j;omega) bd (by unfold b9 d;clear * - j;omega)),
    fRow inv pos (paid _ (by clear * - pos;omega) bf price)⟩

private theorem entrance {j q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) (ht : 0<t) :
    (P (w-1) ↔ P (2^(3*h-5)*(3^7*t)-17)) ∧
    (P (w-1) ↔ P (2^(3*h)*(3^4*t)-17)) := by
  have ex : 8^h*t=32*(2^(3*h-5)*t) := by
    rw [show 8^h=2^(3*h) by rw [pow_mul];rfl,←Nat.mul_assoc,show (32:ℕ)=2^5 by decide,
      ←pow_add,show 5+(3*h-5)=3*h by omega]
  have eq : 2097152*(2^(3*h-5)*t)=6561*(48341+59049*j)+6688 := by
    norm_num at scale run
    linarith only [scale,run,entry,ex]
  obtain ⟨d,f⟩ := rows inv paid scale eq
  have n := toNear inv out ht
  rw [ex,←Nat.mul_assoc,show (32:ℕ)*32=1024 by decide] at n
  rw [show 2^(3*h-5)*(3^7*t)=2187*(2^(3*h-5)*t) by ring,
      show 2^(3*h)*(3^4*t)=2592*(2^(3*h-5)*t) by
        rw [show 2^(3*h)*(3^4*t)=81*(8^h*t) by rw [pow_mul];ring,ex];ring]
  exact ⟨n.trans d,n.trans f⟩

/- The shorter length m pays for all three earlier comparisons. -/
private theorem shorter {H h m t : ℕ} (paid : Paid P H)
    (res : t%8=5) (cost : 41*(8^h*t)≤H) (large : 9 ≤ m) (small : m+1≤h) :
    (P (3*(9^m*t)-5) ↔ P 1) ∧ (P (3*(3*(9^m*t))-7) ↔ P 1) ∧
    (P (9*(3*(9^m*t))-10) ↔ P 1) := by
  have p := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (show 0<(8:ℕ) by decide) small)
  rw [pow_succ',Nat.mul_assoc] at p
  have price : 216*(8^m*t)≤H := by clear * - cost p;omega
  rw [←Nat.mul_assoc 3 3,←Nat.mul_assoc 9 3]
  exact B09ExtraRay.shifted inv paid res large price

omit inv in
private theorem digits {h t w m n δ : ℕ} (out : 8*w+5=81*(9^h*t)) (odd : w%2=1)
    (fit : h=2*n+δ+m) : (9^δ*(9^m*t))%16=13 := by
  have a : (9^h*t)%16=13 := by clear * - out odd;omega
  have e : 9^(2*n)%16=1 := by rw [pow_mul,Nat.pow_mod];simp
  rw [fit,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc,
      Nat.mul_mod (9^(2*n)),e,one_mul,Nat.mod_mod] at a
  exact a

private theorem case37 {H h t w L e : ℕ} (paid : Paid P H)
    (res : t%8=5) (cost : 41*(8^h*t)≤H)
    (out : 8*w+5=81*(9^h*t)) (odd : w%2=1)
    (image : P (w-1) ↔ P (2^L*(3^e*t)-17))
    (n m k : ℕ) (large : 9 ≤ m) (fit : h=2*n+1+m)
    (len : L=11*k+2) (endpoint : 7*k+e+2=2*m+4) :
    P (w-1) ↔ P 1 := by
  have dg := digits out odd fit
  have digit : 3*(9^m*t)%16=15 := by norm_num at dg;clear * - dg;omega
  obtain ⟨a,b,c⟩ := shorter inv paid res cost large (by clear * - fit;omega)
  have value := terminal37 inv digit a b c
  have ht : 0<t := by omega
  have bound : 5≤3^(7*k+e)*t := by
    have e1 : 2≤7*k+e := by clear * - large endpoint;omega
    exact le_trans (show 5≤3^2 by decide)
      ((Nat.pow_le_pow_right (by decide) e1).trans (Nat.le_mul_of_pos_right _ ht))
  obtain ⟨v,hv⟩ : ∃ v, 3^(7*k+e)*t=5+v := ⟨3^(7*k+e)*t-5,by clear * - bound;omega⟩
  have last : 9*(3^(7*k+e)*t)=27*(3*(9^m*t)) := by
    rw [←Nat.mul_assoc, Nat.mul_comm 9,show (9:ℕ)=3^2 by decide,←pow_add,endpoint,pow_add,pow_mul]
    ring
  rw [image,len,roll inv k 2 e t ht,hv,show 2^2*(5+v)-17=3+2^2*1*v by omega,
      nf inv 2 3 1 8 9 v (by decide +kernel),
      show 8+9*v=27*(3*(9^m*t))-37 by clear * - last hv;omega]
  exact value

private theorem case61 {H h t w L e : ℕ} (paid : Paid P H)
    (res : t%8=5) (cost : 41*(8^h*t)≤H)
    (out : 8*w+5=81*(9^h*t)) (odd : w%2=1)
    (image : P (w-1) ↔ P (2^L*(3^e*t)-17))
    (n m k : ℕ) (large : 9 ≤ m) (fit : h=2*n+2+m)
    (len : L=11*k+6) (endpoint : 7*k+e+5=2*m+4) :
    P (w-1) ↔ P 1 := by
  have dg := digits out odd fit
  have digit : 3*(9^m*t)%16=7 := by norm_num at dg;clear * - dg;omega
  obtain ⟨a,b,_⟩ := shorter inv paid res cost large (by clear * - fit;omega)
  have value := terminal61 inv digit a b
  have ht : 0<t := by omega
  have bound : 0<3^(7*k+e)*t := by positivity
  obtain ⟨v,hv⟩ : ∃ v, 3^(7*k+e)*t=1+v := ⟨3^(7*k+e)*t-1,by clear * - bound;omega⟩
  have last : 243*(3^(7*k+e)*t)=27*(3*(9^m*t)) := by
    rw [←Nat.mul_assoc, Nat.mul_comm 243,show (243:ℕ)=3^5 by decide,←pow_add,endpoint,pow_add,pow_mul]
    ring
  rw [image,len,roll inv k 6 e t ht,hv,show 2^6*(1+v)-17=47+2^6*1*v by omega,
      nf inv 6 47 1 182 243 v (by decide +kernel),
      show 182+243*v=27*(3*(9^m*t))-61 by clear * - last hv;omega]
  exact value

/-- At depth five four infinite families of signed lengths have no
restriction on the terminal output or upper bound on the entrance. -/
theorem close {j q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (len : ∃ n : ℕ, h=28+44*n ∨ h=30+44*n ∨ h=55+44*n ∨ h=57+44*n) :
    Q P (b9 j) := by
  obtain ⟨n,len⟩ := len
  have large : 9≤h := by clear * - len;omega
  have cost : 41*(8^h*t)≤b9 j := by
    unfold b9
    norm_num at scale run
    linarith only [scale,run,entry,Nat.zero_le j]
  by_cases div : 4 ∣ w
  · exact B09QuarterRay.quarter inv paid scale run entry out (by decide) (by decide) large div
  by_cases odd : w%2=1
  · refine B09QuarterRay.close inv paid scale run entry out (by decide) (by decide) large ?_
    have res : t%8=5 := by
      have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
      have p := congrArg (fun x : ℕ => x%8) out
      change (8*w+5)%8=(81*(9^h*t))%8 at p
      rw [Nat.mul_mod 81,Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul,Nat.mod_mod] at p
      clear * - p;omega
    obtain ⟨d,f⟩ := entrance inv paid scale run entry out large (by clear * - res;omega)
    rcases len with e|e|e|e
    · apply case37 inv paid res cost out odd d n (27+42*n) (7+12*n) <;> clear * - e <;> omega
    · apply case37 inv paid res cost out odd f n (29+42*n) (8+12*n) <;> clear * - e <;> omega
    · apply case61 inv paid res cost out odd d n (53+42*n) (14+12*n) <;> clear * - e <;> omega
    · apply case61 inv paid res cost out odd f n (55+42*n) (15+12*n) <;> clear * - e <;> omega
  have p := B09QuarterRay.upper inv paid out large (by clear * - cost;omega)
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,
      B09ShallowRight.right inv paid scale run entry large (by decide) (by decide)]
  obtain ⟨m,hm⟩ : ∃ m, w=2+4*m := ⟨w/4,by clear * - div odd;omega⟩
  rw [show 2*w+1=5+2^3*1*m by clear * - hm;omega,
      nf inv 3 5 1 2 3 m (by decide +kernel)] at p
  rw [show w=2+2^2*1*m by clear * - hm;omega,
      nf inv 2 2 1 2 3 m (by decide +kernel)]
  exact p

#print axioms close
end CollatzConjecture.B09SignedSeries
