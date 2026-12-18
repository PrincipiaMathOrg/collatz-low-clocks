import Collatz.Community.Ledger.OneFamilySparseCharacterConnectorGuard
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow0
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow1
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow2
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow3
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow4
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow5

namespace CollatzConjecture.OneFamilySparseCharacterWindowUnion
open OneFamilySparseCharacterWindow OneFamilySparseCharacterWindow0 OneFamilySparseCharacterWindow1 OneFamilySparseCharacterWindow2 OneFamilySparseCharacterWindow3 OneFamilySparseCharacterWindow4 OneFamilySparseCharacterWindow5 OneFamilySparseCharacterConnectorGuard
open OneFamilySparseCharacterConnector (buyer)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem extend (f : ℕ → Bool) {k : ℕ} (prev : ∀ j<k, f j=false) (last : f k=false) :
    ∀ j<k+1, f j=false := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
  · exact prev j lt
  · simpa only [eq] using last

private theorem blocks (f : ℕ → Bool) (b0:f 0=false) (b1:f 1=false) (b2:f 2=false) (b3:f 3=false) (b4:f 4=false) (b5:f 5=false) (b6:f 6=false) (b7:f 7=false) (b8:f 8=false) (b9:f 9=false) (b10:f 10=false) (b11:f 11=false) (b12:f 12=false) (b13:f 13=false) (b14:f 14=false) (b15:f 15=false) (b16:f 16=false) (b17:f 17=false) (b18:f 18=false) (b19:f 19=false) (b20:f 20=false) (b21:f 21=false) (b22:f 22=false) (b23:f 23=false) (b24:f 24=false) (b25:f 25=false) (b26:f 26=false) (b27:f 27=false) (b28:f 28=false) (b29:f 29=false) (b30:f 30=false) (b31:f 31=false) (b32:f 32=false) (b33:f 33=false) (b34:f 34=false) (b35:f 35=false) (b36:f 36=false) (b37:f 37=false) (b38:f 38=false) (b39:f 39=false) (b40:f 40=false) (b41:f 41=false) (b42:f 42=false) (b43:f 43=false) (b44:f 44=false) (b45:f 45=false) (b46:f 46=false) (b47:f 47=false) (b48:f 48=false) (b49:f 49=false) (b50:f 50=false) : ∀ j<51, f j=false := by
  have p0 : ∀j<0, f j=false := by omega
  have p1 : ∀ j<1, f j=false := @extend f 0 p0 b0
  have p2 : ∀ j<2, f j=false := @extend f 1 p1 b1
  have p3 : ∀ j<3, f j=false := @extend f 2 p2 b2
  have p4 : ∀ j<4, f j=false := @extend f 3 p3 b3
  have p5 : ∀ j<5, f j=false := @extend f 4 p4 b4
  have p6 : ∀ j<6, f j=false := @extend f 5 p5 b5
  have p7 : ∀ j<7, f j=false := @extend f 6 p6 b6
  have p8 : ∀ j<8, f j=false := @extend f 7 p7 b7
  have p9 : ∀ j<9, f j=false := @extend f 8 p8 b8
  have p10 : ∀ j<10, f j=false := @extend f 9 p9 b9
  have p11 : ∀ j<11, f j=false := @extend f 10 p10 b10
  have p12 : ∀ j<12, f j=false := @extend f 11 p11 b11
  have p13 : ∀ j<13, f j=false := @extend f 12 p12 b12
  have p14 : ∀ j<14, f j=false := @extend f 13 p13 b13
  have p15 : ∀ j<15, f j=false := @extend f 14 p14 b14
  have p16 : ∀ j<16, f j=false := @extend f 15 p15 b15
  have p17 : ∀ j<17, f j=false := @extend f 16 p16 b16
  have p18 : ∀ j<18, f j=false := @extend f 17 p17 b17
  have p19 : ∀ j<19, f j=false := @extend f 18 p18 b18
  have p20 : ∀ j<20, f j=false := @extend f 19 p19 b19
  have p21 : ∀ j<21, f j=false := @extend f 20 p20 b20
  have p22 : ∀ j<22, f j=false := @extend f 21 p21 b21
  have p23 : ∀ j<23, f j=false := @extend f 22 p22 b22
  have p24 : ∀ j<24, f j=false := @extend f 23 p23 b23
  have p25 : ∀ j<25, f j=false := @extend f 24 p24 b24
  have p26 : ∀ j<26, f j=false := @extend f 25 p25 b25
  have p27 : ∀ j<27, f j=false := @extend f 26 p26 b26
  have p28 : ∀ j<28, f j=false := @extend f 27 p27 b27
  have p29 : ∀ j<29, f j=false := @extend f 28 p28 b28
  have p30 : ∀ j<30, f j=false := @extend f 29 p29 b29
  have p31 : ∀ j<31, f j=false := @extend f 30 p30 b30
  have p32 : ∀ j<32, f j=false := @extend f 31 p31 b31
  have p33 : ∀ j<33, f j=false := @extend f 32 p32 b32
  have p34 : ∀ j<34, f j=false := @extend f 33 p33 b33
  have p35 : ∀ j<35, f j=false := @extend f 34 p34 b34
  have p36 : ∀ j<36, f j=false := @extend f 35 p35 b35
  have p37 : ∀ j<37, f j=false := @extend f 36 p36 b36
  have p38 : ∀ j<38, f j=false := @extend f 37 p37 b37
  have p39 : ∀ j<39, f j=false := @extend f 38 p38 b38
  have p40 : ∀ j<40, f j=false := @extend f 39 p39 b39
  have p41 : ∀ j<41, f j=false := @extend f 40 p40 b40
  have p42 : ∀ j<42, f j=false := @extend f 41 p41 b41
  have p43 : ∀ j<43, f j=false := @extend f 42 p42 b42
  have p44 : ∀ j<44, f j=false := @extend f 43 p43 b43
  have p45 : ∀ j<45, f j=false := @extend f 44 p44 b44
  have p46 : ∀ j<46, f j=false := @extend f 45 p45 b45
  have p47 : ∀ j<47, f j=false := @extend f 46 p46 b46
  have p48 : ∀ j<48, f j=false := @extend f 47 p47 b47
  have p49 : ∀ j<49, f j=false := @extend f 48 p48 b48
  have p50 : ∀ j<50, f j=false := @extend f 49 p49 b49
  have p51 : ∀ j<51, f j=false := @extend f 50 p50 b50
  exact p51

private theorem cover (f b : ℕ → Bool) (bs : ∀ j<51, b j=false)
    (fromBlock : ∀ h, b (h/4)=false → f h=false) : (List.range 204).any f=false := by
  cases test : (List.range 204).any f with
  | false => rfl
  | true =>
    obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp test
    have lim := List.mem_range.mp mem
    rw [fromBlock h (bs _ (by omega))] at hit
    contradiction

theorem excluded : (List.range 204).any eligible=false :=
  cover eligible block (blocks block part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33 part34 part35 part36 part37 part38 part39 part40 part41 part42 part43 part44 part45 part46 part47 part48 part49 part50) (fun h b => reject (h:=h) rfl b)

end CollatzConjecture.OneFamilySparseCharacterWindowUnion
