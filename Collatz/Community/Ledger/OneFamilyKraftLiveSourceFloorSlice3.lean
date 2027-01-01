import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 150..199 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_150 : ChunkSafe 150 :=
  chunk_of_checks 150 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_151 : ChunkSafe 151 :=
  chunk_of_checks 151 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_152 : ChunkSafe 152 :=
  chunk_of_checks 152 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_153 : ChunkSafe 153 :=
  chunk_of_checks 153 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_154 : ChunkSafe 154 :=
  chunk_of_checks 154 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_155 : ChunkSafe 155 :=
  chunk_of_checks 155 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_156 : ChunkSafe 156 :=
  chunk_of_checks 156 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_157 : ChunkSafe 157 :=
  chunk_of_checks 157 [⟨⟨863047,497664,1638442,944784⟩,6189763,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_158 : ChunkSafe 158 :=
  chunk_of_checks 158 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_159 : ChunkSafe 159 :=
  chunk_of_checks 159 [⟨⟨592615,497664,1500058,1259712⟩,822955,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_160 : ChunkSafe 160 :=
  chunk_of_checks 160 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_161 : ChunkSafe 161 :=
  chunk_of_checks 161 [⟨⟨790599,497664,8004826,5038848⟩,344301,16⟩,
    ⟨⟨576327,497664,1094122,944784⟩,5223175,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_162 : ChunkSafe 162 :=
  chunk_of_checks 162 [⟨⟨575559,497664,5827546,5038848⟩,143648,16⟩,
    ⟨⟨741447,497664,7507162,5038848⟩,493173,16⟩,
    ⟨⟨907335,497664,9186778,5038848⟩,318410,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_163 : ChunkSafe 163 :=
  chunk_of_checks 163 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_164 : ChunkSafe 164 :=
  chunk_of_checks 164 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_165 : ChunkSafe 165 :=
  chunk_of_checks 165 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_166 : ChunkSafe 166 :=
  chunk_of_checks 166 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_167 : ChunkSafe 167 :=
  chunk_of_checks 167 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_168 : ChunkSafe 168 :=
  chunk_of_checks 168 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_169 : ChunkSafe 169 :=
  chunk_of_checks 169 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_170 : ChunkSafe 170 :=
  chunk_of_checks 170 [⟨⟨501807,497664,7621210,7558272⟩,983243,21⟩,
    ⟨⟨667695,497664,10140634,7558272⟩,284192,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_171 : ChunkSafe 171 :=
  chunk_of_checks 171 [⟨⟨575535,497664,177004378,153055008⟩,3242372,13⟩,
    ⟨⟨907311,497664,279041050,153055008⟩,1844270,13⟩,
    ⟨⟨649263,497664,9860698,7558272⟩,12339,21⟩,
    ⟨⟨981039,497664,14899546,7558272⟩,711389,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_172 : ChunkSafe 172 :=
  chunk_of_checks 172 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_173 : ChunkSafe 173 :=
  chunk_of_checks 173 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_174 : ChunkSafe 174 :=
  chunk_of_checks 174 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_175 : ChunkSafe 175 :=
  chunk_of_checks 175 [⟨⟨803007,497664,41160394,25509168⟩,4609867,12⟩,
    ⟨⟨968895,497664,49663450,25509168⟩,1813664,12⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_176 : ChunkSafe 176 :=
  chunk_of_checks 176 [⟨⟨904383,497664,5150746,2834352⟩,2961652,16⟩,
    ⟨⟨871551,497664,9927514,5668704⟩,1558604,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_177 : ChunkSafe 177 :=
  chunk_of_checks 177 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_178 : ChunkSafe 178 :=
  chunk_of_checks 178 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_179 : ChunkSafe 179 :=
  chunk_of_checks 179 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_180 : ChunkSafe 180 :=
  chunk_of_checks 180 [⟨⟨945279,497664,10767322,5668704⟩,2646016,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_181 : ChunkSafe 181 :=
  chunk_of_checks 181 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_182 : ChunkSafe 182 :=
  chunk_of_checks 182 [⟨⟨642591,497664,10979290,8503056⟩,397376,24⟩,
    ⟨⟨808479,497664,13813642,8503056⟩,5989781,24⟩,
    ⟨⟨974367,497664,16647994,8503056⟩,3193578,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_183 : ChunkSafe 183 :=
  chunk_of_checks 183 [⟨⟨906783,497664,15493258,8503056⟩,4643461,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_184 : ChunkSafe 184 :=
  chunk_of_checks 184 [⟨⟨925215,497664,15808186,8503056⟩,8061042,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_185 : ChunkSafe 185 :=
  chunk_of_checks 185 [⟨⟨689343,497664,3926026,2834352⟩,2236711,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_186 : ChunkSafe 186 :=
  chunk_of_checks 186 [⟨⟨714687,497664,195377626,136048896⟩,77362,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_187 : ChunkSafe 187 :=
  chunk_of_checks 187 [⟨⟨830463,497664,383109850,229582512⟩,6822960,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_188 : ChunkSafe 188 :=
  chunk_of_checks 188 [⟨⟨809727,497664,13834954,8503056⟩,4606241,27⟩,
    ⟨⟨509055,497664,5798458,5668704⟩,2853143,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_189 : ChunkSafe 189 :=
  chunk_of_checks 189 [⟨⟨803967,497664,9157690,5668704⟩,3008487,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_190 : ChunkSafe 190 :=
  chunk_of_checks 190 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_191 : ChunkSafe 191 :=
  chunk_of_checks 191 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_192 : ChunkSafe 192 :=
  chunk_of_checks 192 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_193 : ChunkSafe 193 :=
  chunk_of_checks 193 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_194 : ChunkSafe 194 :=
  chunk_of_checks 194 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_195 : ChunkSafe 195 :=
  chunk_of_checks 195 [⟨⟨576255,497664,9845866,8503056⟩,463719,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_196 : ChunkSafe 196 :=
  chunk_of_checks 196 [⟨⟨773247,497664,105693274,68024448⟩,666503,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_197 : ChunkSafe 197 :=
  chunk_of_checks 197 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_198 : ChunkSafe 198 :=
  chunk_of_checks 198 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_199 : ChunkSafe 199 :=
  chunk_of_checks 199 []
    (by decide +kernel) (by decide +kernel)

theorem span3 : Span 150 200 := by
  have s : Span 150 151 := span_single chunk_150
  have s : Span 150 152 := span_join s (span_single chunk_151)
  have s : Span 150 153 := span_join s (span_single chunk_152)
  have s : Span 150 154 := span_join s (span_single chunk_153)
  have s : Span 150 155 := span_join s (span_single chunk_154)
  have s : Span 150 156 := span_join s (span_single chunk_155)
  have s : Span 150 157 := span_join s (span_single chunk_156)
  have s : Span 150 158 := span_join s (span_single chunk_157)
  have s : Span 150 159 := span_join s (span_single chunk_158)
  have s : Span 150 160 := span_join s (span_single chunk_159)
  have s : Span 150 161 := span_join s (span_single chunk_160)
  have s : Span 150 162 := span_join s (span_single chunk_161)
  have s : Span 150 163 := span_join s (span_single chunk_162)
  have s : Span 150 164 := span_join s (span_single chunk_163)
  have s : Span 150 165 := span_join s (span_single chunk_164)
  have s : Span 150 166 := span_join s (span_single chunk_165)
  have s : Span 150 167 := span_join s (span_single chunk_166)
  have s : Span 150 168 := span_join s (span_single chunk_167)
  have s : Span 150 169 := span_join s (span_single chunk_168)
  have s : Span 150 170 := span_join s (span_single chunk_169)
  have s : Span 150 171 := span_join s (span_single chunk_170)
  have s : Span 150 172 := span_join s (span_single chunk_171)
  have s : Span 150 173 := span_join s (span_single chunk_172)
  have s : Span 150 174 := span_join s (span_single chunk_173)
  have s : Span 150 175 := span_join s (span_single chunk_174)
  have s : Span 150 176 := span_join s (span_single chunk_175)
  have s : Span 150 177 := span_join s (span_single chunk_176)
  have s : Span 150 178 := span_join s (span_single chunk_177)
  have s : Span 150 179 := span_join s (span_single chunk_178)
  have s : Span 150 180 := span_join s (span_single chunk_179)
  have s : Span 150 181 := span_join s (span_single chunk_180)
  have s : Span 150 182 := span_join s (span_single chunk_181)
  have s : Span 150 183 := span_join s (span_single chunk_182)
  have s : Span 150 184 := span_join s (span_single chunk_183)
  have s : Span 150 185 := span_join s (span_single chunk_184)
  have s : Span 150 186 := span_join s (span_single chunk_185)
  have s : Span 150 187 := span_join s (span_single chunk_186)
  have s : Span 150 188 := span_join s (span_single chunk_187)
  have s : Span 150 189 := span_join s (span_single chunk_188)
  have s : Span 150 190 := span_join s (span_single chunk_189)
  have s : Span 150 191 := span_join s (span_single chunk_190)
  have s : Span 150 192 := span_join s (span_single chunk_191)
  have s : Span 150 193 := span_join s (span_single chunk_192)
  have s : Span 150 194 := span_join s (span_single chunk_193)
  have s : Span 150 195 := span_join s (span_single chunk_194)
  have s : Span 150 196 := span_join s (span_single chunk_195)
  have s : Span 150 197 := span_join s (span_single chunk_196)
  have s : Span 150 198 := span_join s (span_single chunk_197)
  have s : Span 150 199 := span_join s (span_single chunk_198)
  have s : Span 150 200 := span_join s (span_single chunk_199)
  exact s

#print axioms span3
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
