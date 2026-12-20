import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Request classifier on the broad tower parent ray 15485914+31850496n, part 1 of 2.
Every canonical request is one of the three tower rays or misses the ray by a gcd test. -/
namespace CollatzConjecture.OneFamilyTowerRequestChunksA
open TriplingOneFamilySparseRequests
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def ray0 : RequestRay := ⟨615,576,154,144⟩
def ray1 : RequestRay := ⟨507903,497664,150490,147456⟩
def ray2 : RequestRay := ⟨561151,497664,1330138,1179648⟩

/-- The request cannot meet the broad parent ray: residues differ modulo the gcd of strides. -/
def miss (q : RequestRay) : Bool :=
  decide (q.parentBase % Nat.gcd q.parentStride 31850496 ≠ 15485914 % Nat.gcd q.parentStride 31850496)

theorem miss_sound (q : RequestRay) (ok : miss q=true)
    (t n : ℕ) (contact : parent q t=15485914+31850496*n) : False := by
  simp only [miss, decide_eq_true_eq] at ok
  have left : q.parentStride % Nat.gcd q.parentStride 31850496=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have right : 31850496 % Nat.gcd q.parentStride 31850496=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x => x % Nat.gcd q.parentStride 31850496) contact
  change (q.parentBase+q.parentStride*t) % Nat.gcd q.parentStride 31850496 =
    (15485914+31850496*n) % Nat.gcd q.parentStride 31850496 at e
  simp only [Nat.add_mod, Nat.mul_mod, left, right, zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at e
  exact ok e

def towerOK (q : RequestRay) : Bool := decide (q=ray0 ∨ q=ray1 ∨ q=ray2) || miss q

def decodeChunk := OneFamilyPaperRequestBounds.decodeChunk

def chunkOK (i : ℕ) : Bool := (decodeChunk (TriplingMersenneSupport.chunks[i]!)).all towerOK

theorem initial_checked : TriplingMersenneSupport.initialRequests.all towerOK=true := by decide +kernel
theorem checked_0 : chunkOK 0=true := by decide +kernel
theorem checked_1 : chunkOK 1=true := by decide +kernel
theorem checked_2 : chunkOK 2=true := by decide +kernel
theorem checked_3 : chunkOK 3=true := by decide +kernel
theorem checked_4 : chunkOK 4=true := by decide +kernel
theorem checked_5 : chunkOK 5=true := by decide +kernel
theorem checked_6 : chunkOK 6=true := by decide +kernel
theorem checked_7 : chunkOK 7=true := by decide +kernel
theorem checked_8 : chunkOK 8=true := by decide +kernel
theorem checked_9 : chunkOK 9=true := by decide +kernel
theorem checked_10 : chunkOK 10=true := by decide +kernel
theorem checked_11 : chunkOK 11=true := by decide +kernel
theorem checked_12 : chunkOK 12=true := by decide +kernel
theorem checked_13 : chunkOK 13=true := by decide +kernel
theorem checked_14 : chunkOK 14=true := by decide +kernel
theorem checked_15 : chunkOK 15=true := by decide +kernel
theorem checked_16 : chunkOK 16=true := by decide +kernel
theorem checked_17 : chunkOK 17=true := by decide +kernel
theorem checked_18 : chunkOK 18=true := by decide +kernel
theorem checked_19 : chunkOK 19=true := by decide +kernel
theorem checked_20 : chunkOK 20=true := by decide +kernel
theorem checked_21 : chunkOK 21=true := by decide +kernel
theorem checked_22 : chunkOK 22=true := by decide +kernel
theorem checked_23 : chunkOK 23=true := by decide +kernel
theorem checked_24 : chunkOK 24=true := by decide +kernel
theorem checked_25 : chunkOK 25=true := by decide +kernel
theorem checked_26 : chunkOK 26=true := by decide +kernel
theorem checked_27 : chunkOK 27=true := by decide +kernel
theorem checked_28 : chunkOK 28=true := by decide +kernel
theorem checked_29 : chunkOK 29=true := by decide +kernel
theorem checked_30 : chunkOK 30=true := by decide +kernel
theorem checked_31 : chunkOK 31=true := by decide +kernel
theorem checked_32 : chunkOK 32=true := by decide +kernel
theorem checked_33 : chunkOK 33=true := by decide +kernel
theorem checked_34 : chunkOK 34=true := by decide +kernel
theorem checked_35 : chunkOK 35=true := by decide +kernel
theorem checked_36 : chunkOK 36=true := by decide +kernel
theorem checked_37 : chunkOK 37=true := by decide +kernel
theorem checked_38 : chunkOK 38=true := by decide +kernel
theorem checked_39 : chunkOK 39=true := by decide +kernel
theorem checked_40 : chunkOK 40=true := by decide +kernel
theorem checked_41 : chunkOK 41=true := by decide +kernel
theorem checked_42 : chunkOK 42=true := by decide +kernel
theorem checked_43 : chunkOK 43=true := by decide +kernel
theorem checked_44 : chunkOK 44=true := by decide +kernel
theorem checked_45 : chunkOK 45=true := by decide +kernel
theorem checked_46 : chunkOK 46=true := by decide +kernel
theorem checked_47 : chunkOK 47=true := by decide +kernel
theorem checked_48 : chunkOK 48=true := by decide +kernel
theorem checked_49 : chunkOK 49=true := by decide +kernel
theorem checked_50 : chunkOK 50=true := by decide +kernel
theorem checked_51 : chunkOK 51=true := by decide +kernel
theorem checked_52 : chunkOK 52=true := by decide +kernel
theorem checked_53 : chunkOK 53=true := by decide +kernel
theorem checked_54 : chunkOK 54=true := by decide +kernel
theorem checked_55 : chunkOK 55=true := by decide +kernel
theorem checked_56 : chunkOK 56=true := by decide +kernel
theorem checked_57 : chunkOK 57=true := by decide +kernel
theorem checked_58 : chunkOK 58=true := by decide +kernel
theorem checked_59 : chunkOK 59=true := by decide +kernel
theorem checked_60 : chunkOK 60=true := by decide +kernel
theorem checked_61 : chunkOK 61=true := by decide +kernel
theorem checked_62 : chunkOK 62=true := by decide +kernel
theorem checked_63 : chunkOK 63=true := by decide +kernel
theorem checked_64 : chunkOK 64=true := by decide +kernel
theorem checked_65 : chunkOK 65=true := by decide +kernel
theorem checked_66 : chunkOK 66=true := by decide +kernel
theorem checked_67 : chunkOK 67=true := by decide +kernel
theorem checked_68 : chunkOK 68=true := by decide +kernel
theorem checked_69 : chunkOK 69=true := by decide +kernel
theorem checked_70 : chunkOK 70=true := by decide +kernel
theorem checked_71 : chunkOK 71=true := by decide +kernel
theorem checked_72 : chunkOK 72=true := by decide +kernel
theorem checked_73 : chunkOK 73=true := by decide +kernel
theorem checked_74 : chunkOK 74=true := by decide +kernel
theorem checked_75 : chunkOK 75=true := by decide +kernel
theorem checked_76 : chunkOK 76=true := by decide +kernel
theorem checked_77 : chunkOK 77=true := by decide +kernel
theorem checked_78 : chunkOK 78=true := by decide +kernel
theorem checked_79 : chunkOK 79=true := by decide +kernel
theorem checked_80 : chunkOK 80=true := by decide +kernel
theorem checked_81 : chunkOK 81=true := by decide +kernel
theorem checked_82 : chunkOK 82=true := by decide +kernel
theorem checked_83 : chunkOK 83=true := by decide +kernel
theorem checked_84 : chunkOK 84=true := by decide +kernel
theorem checked_85 : chunkOK 85=true := by decide +kernel
theorem checked_86 : chunkOK 86=true := by decide +kernel
theorem checked_87 : chunkOK 87=true := by decide +kernel
theorem checked_88 : chunkOK 88=true := by decide +kernel
theorem checked_89 : chunkOK 89=true := by decide +kernel
theorem checked_90 : chunkOK 90=true := by decide +kernel
theorem checked_91 : chunkOK 91=true := by decide +kernel
theorem checked_92 : chunkOK 92=true := by decide +kernel
theorem checked_93 : chunkOK 93=true := by decide +kernel
theorem checked_94 : chunkOK 94=true := by decide +kernel
theorem checked_95 : chunkOK 95=true := by decide +kernel
theorem checked_96 : chunkOK 96=true := by decide +kernel
theorem checked_97 : chunkOK 97=true := by decide +kernel
theorem checked_98 : chunkOK 98=true := by decide +kernel
theorem checked_99 : chunkOK 99=true := by decide +kernel
theorem checked_100 : chunkOK 100=true := by decide +kernel
theorem checked_101 : chunkOK 101=true := by decide +kernel
theorem checked_102 : chunkOK 102=true := by decide +kernel
theorem checked_103 : chunkOK 103=true := by decide +kernel
theorem checked_104 : chunkOK 104=true := by decide +kernel
theorem checked_105 : chunkOK 105=true := by decide +kernel
theorem checked_106 : chunkOK 106=true := by decide +kernel
theorem checked_107 : chunkOK 107=true := by decide +kernel
theorem checked_108 : chunkOK 108=true := by decide +kernel
theorem checked_109 : chunkOK 109=true := by decide +kernel
theorem checked_110 : chunkOK 110=true := by decide +kernel
theorem checked_111 : chunkOK 111=true := by decide +kernel
theorem checked_112 : chunkOK 112=true := by decide +kernel
theorem checked_113 : chunkOK 113=true := by decide +kernel
theorem checked_114 : chunkOK 114=true := by decide +kernel
theorem checked_115 : chunkOK 115=true := by decide +kernel
theorem checked_116 : chunkOK 116=true := by decide +kernel
theorem checked_117 : chunkOK 117=true := by decide +kernel
theorem checked_118 : chunkOK 118=true := by decide +kernel
theorem checked_119 : chunkOK 119=true := by decide +kernel
theorem checked_120 : chunkOK 120=true := by decide +kernel
theorem checked_121 : chunkOK 121=true := by decide +kernel
theorem checked_122 : chunkOK 122=true := by decide +kernel
theorem checked_123 : chunkOK 123=true := by decide +kernel
theorem checked_124 : chunkOK 124=true := by decide +kernel
theorem checked_125 : chunkOK 125=true := by decide +kernel
theorem checked_126 : chunkOK 126=true := by decide +kernel
theorem checked_127 : chunkOK 127=true := by decide +kernel
theorem checked_128 : chunkOK 128=true := by decide +kernel
theorem checked_129 : chunkOK 129=true := by decide +kernel
theorem checked_130 : chunkOK 130=true := by decide +kernel
theorem checked_131 : chunkOK 131=true := by decide +kernel
theorem checked_132 : chunkOK 132=true := by decide +kernel
theorem checked_133 : chunkOK 133=true := by decide +kernel
theorem checked_134 : chunkOK 134=true := by decide +kernel
theorem checked_135 : chunkOK 135=true := by decide +kernel
theorem checked_136 : chunkOK 136=true := by decide +kernel
theorem checked_137 : chunkOK 137=true := by decide +kernel
theorem checked_138 : chunkOK 138=true := by decide +kernel
theorem checked_139 : chunkOK 139=true := by decide +kernel
theorem checked_140 : chunkOK 140=true := by decide +kernel
theorem checked_141 : chunkOK 141=true := by decide +kernel
theorem checked_142 : chunkOK 142=true := by decide +kernel
theorem checked_143 : chunkOK 143=true := by decide +kernel
theorem checked_144 : chunkOK 144=true := by decide +kernel
theorem checked_145 : chunkOK 145=true := by decide +kernel
theorem checked_146 : chunkOK 146=true := by decide +kernel
theorem checked_147 : chunkOK 147=true := by decide +kernel

end CollatzConjecture.OneFamilyTowerRequestChunksA
