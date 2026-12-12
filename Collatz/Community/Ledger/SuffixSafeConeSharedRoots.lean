import Collatz.Community.Ledger.SuffixSafeConeSharedLeaves000
import Collatz.Community.Ledger.SuffixSafeConeSharedLeaves001

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private theorem sharedAt128N36 : scan sharedGate 36 128=true := by
  apply combine (test:=sharedGate) (k:=35) (v:=128) (by decide +kernel) sharedAt256N35
  intro _;exact sharedAt85N35
private theorem sharedAt512N36 : scan sharedGate 36 512=true := by
  apply combine (test:=sharedGate) (k:=35) (v:=512) (by decide +kernel) sharedAt1024N35
  intro _;exact sharedAt341N35
private theorem sharedAt908N36 : scan sharedGate 36 908=true := by
  apply combine (test:=sharedGate) (k:=35) (v:=908) (by decide +kernel) sharedAt1816N35
  intro _;exact sharedAt605N35
private theorem sharedAt2720N36 : scan sharedGate 36 2720=true := by
  apply combine (test:=sharedGate) (k:=35) (v:=2720) (by decide +kernel) sharedAt5440N35
  intro _;exact sharedAt1813N35
private theorem sharedAt11N37 : scan sharedGate 37 11=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=11) (by decide +kernel) sharedAt22N36
  intro _;exact sharedAt7N36
private theorem sharedAt20N37 : scan sharedGate 37 20=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=20) (by decide +kernel) sharedAt40N36
  intro _;exact sharedAt13N36
private theorem sharedAt26N37 : scan sharedGate 37 26=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=26) (by decide +kernel) sharedAt52N36
  intro _;exact sharedAt17N36
private theorem sharedAt44N37 : scan sharedGate 37 44=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=44) (by decide +kernel) sharedAt88N36
  intro _;exact sharedAt29N36
private theorem sharedAt64N37 : scan sharedGate 37 64=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=64) (by decide +kernel) sharedAt128N36
  decide +kernel
private theorem sharedAt80N37 : scan sharedGate 37 80=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=80) (by decide +kernel) sharedAt160N36
  intro _;exact sharedAt53N36
private theorem sharedAt256N37 : scan sharedGate 37 256=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=256) (by decide +kernel) sharedAt512N36
  decide +kernel
private theorem sharedAt341N37 : scan sharedGate 37 341=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=341) (by decide +kernel) sharedAt682N36
  intro _;exact sharedAt227N36
private theorem sharedAt416N37 : scan sharedGate 37 416=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=416) (by decide +kernel) sharedAt832N36
  intro _;exact sharedAt277N36
private theorem sharedAt452N37 : scan sharedGate 37 452=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=452) (by decide +kernel) sharedAt904N36
  intro _;exact sharedAt301N36
private theorem sharedAt454N37 : scan sharedGate 37 454=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=454) (by decide +kernel) sharedAt908N36
  decide +kernel
private theorem sharedAt1280N37 : scan sharedGate 37 1280=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=1280) (by decide +kernel) sharedAt2560N36
  intro _;exact sharedAt853N36
private theorem sharedAt1360N37 : scan sharedGate 37 1360=true := by
  apply combine (test:=sharedGate) (k:=36) (v:=1360) (by decide +kernel) sharedAt2720N36
  decide +kernel
private theorem sharedAt2N38 : scan sharedGate 38 2=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=2) (by decide +kernel) sharedAt4N37
  intro _;exact sharedAt1N37
private theorem sharedAt8N38 : scan sharedGate 38 8=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=8) (by decide +kernel) sharedAt16N37
  intro _;exact sharedAt5N37
private theorem sharedAt10N38 : scan sharedGate 38 10=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=10) (by decide +kernel) sharedAt20N37
  decide +kernel
private theorem sharedAt13N38 : scan sharedGate 38 13=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=13) (by decide +kernel) sharedAt26N37
  decide +kernel
private theorem sharedAt17N38 : scan sharedGate 38 17=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=17) (by decide +kernel) sharedAt34N37
  intro _;exact sharedAt11N37
private theorem sharedAt22N38 : scan sharedGate 38 22=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=22) (by decide +kernel) sharedAt44N37
  decide +kernel
private theorem sharedAt32N38 : scan sharedGate 38 32=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=32) (by decide +kernel) sharedAt64N37
  decide +kernel
private theorem sharedAt40N38 : scan sharedGate 38 40=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=40) (by decide +kernel) sharedAt80N37
  decide +kernel
private theorem sharedAt53N38 : scan sharedGate 38 53=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=53) (by decide +kernel) sharedAt106N37
  intro _;exact sharedAt35N37
private theorem sharedAt128N38 : scan sharedGate 38 128=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=128) (by decide +kernel) sharedAt256N37
  intro _;exact sharedAt85N37
private theorem sharedAt170N38 : scan sharedGate 38 170=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=170) (by decide +kernel) sharedAt340N37
  intro _;exact sharedAt113N37
private theorem sharedAt208N38 : scan sharedGate 38 208=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=208) (by decide +kernel) sharedAt416N37
  decide +kernel
private theorem sharedAt226N38 : scan sharedGate 38 226=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=226) (by decide +kernel) sharedAt452N37
  decide +kernel
private theorem sharedAt227N38 : scan sharedGate 38 227=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=227) (by decide +kernel) sharedAt454N37
  intro _;exact sharedAt151N37
private theorem sharedAt512N38 : scan sharedGate 38 512=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=512) (by decide +kernel) sharedAt1024N37
  intro _;exact sharedAt341N37
private theorem sharedAt640N38 : scan sharedGate 38 640=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=640) (by decide +kernel) sharedAt1280N37
  decide +kernel
private theorem sharedAt680N38 : scan sharedGate 38 680=true := by
  apply combine (test:=sharedGate) (k:=37) (v:=680) (by decide +kernel) sharedAt1360N37
  decide +kernel
private theorem sharedAt1N39 : scan sharedGate 39 1=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=1) (by decide +kernel) sharedAt2N38
  decide +kernel
private theorem sharedAt4N39 : scan sharedGate 39 4=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=4) (by decide +kernel) sharedAt8N38
  decide +kernel
private theorem sharedAt5N39 : scan sharedGate 39 5=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=5) (by decide +kernel) sharedAt10N38
  decide +kernel
private theorem sharedAt11N39 : scan sharedGate 39 11=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=11) (by decide +kernel) sharedAt22N38
  intro _;exact sharedAt7N38
private theorem sharedAt16N39 : scan sharedGate 39 16=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=16) (by decide +kernel) sharedAt32N38
  decide +kernel
private theorem sharedAt20N39 : scan sharedGate 39 20=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=20) (by decide +kernel) sharedAt40N38
  intro _;exact sharedAt13N38
private theorem sharedAt26N39 : scan sharedGate 39 26=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=26) (by decide +kernel) sharedAt52N38
  intro _;exact sharedAt17N38
private theorem sharedAt35N39 : scan sharedGate 39 35=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=35) (by decide +kernel) sharedAt70N38
  intro _;exact sharedAt23N38
private theorem sharedAt64N39 : scan sharedGate 39 64=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=64) (by decide +kernel) sharedAt128N38
  decide +kernel
private theorem sharedAt80N39 : scan sharedGate 39 80=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=80) (by decide +kernel) sharedAt160N38
  intro _;exact sharedAt53N38
private theorem sharedAt85N39 : scan sharedGate 39 85=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=85) (by decide +kernel) sharedAt170N38
  decide +kernel
private theorem sharedAt104N39 : scan sharedGate 39 104=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=104) (by decide +kernel) sharedAt208N38
  decide +kernel
private theorem sharedAt113N39 : scan sharedGate 39 113=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=113) (by decide +kernel) sharedAt226N38
  decide +kernel
private theorem sharedAt256N39 : scan sharedGate 39 256=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=256) (by decide +kernel) sharedAt512N38
  decide +kernel
private theorem sharedAt320N39 : scan sharedGate 39 320=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=320) (by decide +kernel) sharedAt640N38
  decide +kernel
private theorem sharedAt340N39 : scan sharedGate 39 340=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=340) (by decide +kernel) sharedAt680N38
  decide +kernel
private theorem sharedAt341N39 : scan sharedGate 39 341=true := by
  apply combine (test:=sharedGate) (k:=38) (v:=341) (by decide +kernel) sharedAt682N38
  intro _;exact sharedAt227N38
private theorem sharedAt2N40 : scan sharedGate 40 2=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=2) (by decide +kernel) sharedAt4N39
  intro _;exact sharedAt1N39
private theorem sharedAt8N40 : scan sharedGate 40 8=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=8) (by decide +kernel) sharedAt16N39
  intro _;exact sharedAt5N39
private theorem sharedAt10N40 : scan sharedGate 40 10=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=10) (by decide +kernel) sharedAt20N39
  decide +kernel
private theorem sharedAt13N40 : scan sharedGate 40 13=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=13) (by decide +kernel) sharedAt26N39
  decide +kernel
private theorem sharedAt17N40 : scan sharedGate 40 17=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=17) (by decide +kernel) sharedAt34N39
  intro _;exact sharedAt11N39
private theorem sharedAt32N40 : scan sharedGate 40 32=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=32) (by decide +kernel) sharedAt64N39
  decide +kernel
private theorem sharedAt40N40 : scan sharedGate 40 40=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=40) (by decide +kernel) sharedAt80N39
  decide +kernel
private theorem sharedAt52N40 : scan sharedGate 40 52=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=52) (by decide +kernel) sharedAt104N39
  decide +kernel
private theorem sharedAt53N40 : scan sharedGate 40 53=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=53) (by decide +kernel) sharedAt106N39
  intro _;exact sharedAt35N39
private theorem sharedAt128N40 : scan sharedGate 40 128=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=128) (by decide +kernel) sharedAt256N39
  intro _;exact sharedAt85N39
private theorem sharedAt160N40 : scan sharedGate 40 160=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=160) (by decide +kernel) sharedAt320N39
  decide +kernel
private theorem sharedAt170N40 : scan sharedGate 40 170=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=170) (by decide +kernel) sharedAt340N39
  intro _;exact sharedAt113N39
private theorem sharedAt512N40 : scan sharedGate 40 512=true := by
  apply combine (test:=sharedGate) (k:=39) (v:=512) (by decide +kernel) sharedAt1024N39
  intro _;exact sharedAt341N39
private theorem sharedAt1N41 : scan sharedGate 41 1=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=1) (by decide +kernel) sharedAt2N40
  decide +kernel
private theorem sharedAt4N41 : scan sharedGate 41 4=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=4) (by decide +kernel) sharedAt8N40
  decide +kernel
private theorem sharedAt5N41 : scan sharedGate 41 5=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=5) (by decide +kernel) sharedAt10N40
  decide +kernel
private theorem sharedAt16N41 : scan sharedGate 41 16=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=16) (by decide +kernel) sharedAt32N40
  decide +kernel
private theorem sharedAt20N41 : scan sharedGate 41 20=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=20) (by decide +kernel) sharedAt40N40
  intro _;exact sharedAt13N40
private theorem sharedAt26N41 : scan sharedGate 41 26=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=26) (by decide +kernel) sharedAt52N40
  intro _;exact sharedAt17N40
private theorem sharedAt64N41 : scan sharedGate 41 64=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=64) (by decide +kernel) sharedAt128N40
  decide +kernel
private theorem sharedAt80N41 : scan sharedGate 41 80=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=80) (by decide +kernel) sharedAt160N40
  intro _;exact sharedAt53N40
private theorem sharedAt85N41 : scan sharedGate 41 85=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=85) (by decide +kernel) sharedAt170N40
  decide +kernel
private theorem sharedAt256N41 : scan sharedGate 41 256=true := by
  apply combine (test:=sharedGate) (k:=40) (v:=256) (by decide +kernel) sharedAt512N40
  decide +kernel
private theorem sharedAt2N42 : scan sharedGate 42 2=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=2) (by decide +kernel) sharedAt4N41
  intro _;exact sharedAt1N41
private theorem sharedAt8N42 : scan sharedGate 42 8=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=8) (by decide +kernel) sharedAt16N41
  intro _;exact sharedAt5N41
private theorem sharedAt10N42 : scan sharedGate 42 10=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=10) (by decide +kernel) sharedAt20N41
  decide +kernel
private theorem sharedAt13N42 : scan sharedGate 42 13=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=13) (by decide +kernel) sharedAt26N41
  decide +kernel
private theorem sharedAt32N42 : scan sharedGate 42 32=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=32) (by decide +kernel) sharedAt64N41
  decide +kernel
private theorem sharedAt40N42 : scan sharedGate 42 40=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=40) (by decide +kernel) sharedAt80N41
  decide +kernel
private theorem sharedAt128N42 : scan sharedGate 42 128=true := by
  apply combine (test:=sharedGate) (k:=41) (v:=128) (by decide +kernel) sharedAt256N41
  intro _;exact sharedAt85N41
private theorem sharedAt1N43 : scan sharedGate 43 1=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=1) (by decide +kernel) sharedAt2N42
  decide +kernel
private theorem sharedAt4N43 : scan sharedGate 43 4=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=4) (by decide +kernel) sharedAt8N42
  decide +kernel
private theorem sharedAt5N43 : scan sharedGate 43 5=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=5) (by decide +kernel) sharedAt10N42
  decide +kernel
private theorem sharedAt16N43 : scan sharedGate 43 16=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=16) (by decide +kernel) sharedAt32N42
  decide +kernel
private theorem sharedAt20N43 : scan sharedGate 43 20=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=20) (by decide +kernel) sharedAt40N42
  intro _;exact sharedAt13N42
private theorem sharedAt64N43 : scan sharedGate 43 64=true := by
  apply combine (test:=sharedGate) (k:=42) (v:=64) (by decide +kernel) sharedAt128N42
  decide +kernel
private theorem sharedAt2N44 : scan sharedGate 44 2=true := by
  apply combine (test:=sharedGate) (k:=43) (v:=2) (by decide +kernel) sharedAt4N43
  intro _;exact sharedAt1N43
private theorem sharedAt8N44 : scan sharedGate 44 8=true := by
  apply combine (test:=sharedGate) (k:=43) (v:=8) (by decide +kernel) sharedAt16N43
  intro _;exact sharedAt5N43
private theorem sharedAt10N44 : scan sharedGate 44 10=true := by
  apply combine (test:=sharedGate) (k:=43) (v:=10) (by decide +kernel) sharedAt20N43
  decide +kernel
private theorem sharedAt32N44 : scan sharedGate 44 32=true := by
  apply combine (test:=sharedGate) (k:=43) (v:=32) (by decide +kernel) sharedAt64N43
  decide +kernel
private theorem sharedAt1N45 : scan sharedGate 45 1=true := by
  apply combine (test:=sharedGate) (k:=44) (v:=1) (by decide +kernel) sharedAt2N44
  decide +kernel
private theorem sharedAt4N45 : scan sharedGate 45 4=true := by
  apply combine (test:=sharedGate) (k:=44) (v:=4) (by decide +kernel) sharedAt8N44
  decide +kernel
private theorem sharedAt5N45 : scan sharedGate 45 5=true := by
  apply combine (test:=sharedGate) (k:=44) (v:=5) (by decide +kernel) sharedAt10N44
  decide +kernel
private theorem sharedAt16N45 : scan sharedGate 45 16=true := by
  apply combine (test:=sharedGate) (k:=44) (v:=16) (by decide +kernel) sharedAt32N44
  decide +kernel
private theorem sharedAt2N46 : scan sharedGate 46 2=true := by
  apply combine (test:=sharedGate) (k:=45) (v:=2) (by decide +kernel) sharedAt4N45
  intro _;exact sharedAt1N45
private theorem sharedAt8N46 : scan sharedGate 46 8=true := by
  apply combine (test:=sharedGate) (k:=45) (v:=8) (by decide +kernel) sharedAt16N45
  intro _;exact sharedAt5N45
private theorem sharedAt1N47 : scan sharedGate 47 1=true := by
  apply combine (test:=sharedGate) (k:=46) (v:=1) (by decide +kernel) sharedAt2N46
  decide +kernel
private theorem sharedAt4N47 : scan sharedGate 47 4=true := by
  apply combine (test:=sharedGate) (k:=46) (v:=4) (by decide +kernel) sharedAt8N46
  decide +kernel
private theorem sharedAt2N48 : scan sharedGate 48 2=true := by
  apply combine (test:=sharedGate) (k:=47) (v:=2) (by decide +kernel) sharedAt4N47
  intro _;exact sharedAt1N47
private theorem sharedAt1N49 : scan sharedGate 49 1=true := by
  apply combine (test:=sharedGate) (k:=48) (v:=1) (by decide +kernel) sharedAt2N48
  decide +kernel
theorem sharedRoots (p : ℕ × ℕ) (mem : p∈sharedHeavy) : scan sharedGate (p.2-1) p.1=true := by
  simp only [sharedHeavy,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e
  · subst p; exact sharedAt1N49
  · subst p; exact sharedAt2N48

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
