import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock1A
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard1632 : Good 1632 24 := page (by decide +kernel)
private theorem shard1656 : Good 1656 24 := page (by decide +kernel)
private theorem shard1680 : Good 1680 24 := page (by decide +kernel)
private theorem shard1704 : Good 1704 24 := page (by decide +kernel)
private theorem range1632 : Good 1632 96 := (join (join shard1632 shard1656) (join shard1680 shard1704))
private theorem shard1728 : Good 1728 24 := page (by decide +kernel)
private theorem shard1752 : Good 1752 24 := page (by decide +kernel)
private theorem shard1776 : Good 1776 24 := page (by decide +kernel)
private theorem shard1800 : Good 1800 24 := page (by decide +kernel)
private theorem range1728 : Good 1728 96 := (join (join shard1728 shard1752) (join shard1776 shard1800))
private theorem shard1824 : Good 1824 24 := page (by decide +kernel)
private theorem shard1848 : Good 1848 24 := page (by decide +kernel)
private theorem shard1872 : Good 1872 24 := page (by decide +kernel)
private theorem shard1896 : Good 1896 24 := page (by decide +kernel)
private theorem range1824 : Good 1824 96 := (join (join shard1824 shard1848) (join shard1872 shard1896))
private theorem shard1920 : Good 1920 24 := page (by decide +kernel)
private theorem shard1944 : Good 1944 24 := page (by decide +kernel)
private theorem shard1968 : Good 1968 24 := page (by decide +kernel)
private theorem shard1992 : Good 1992 24 := page (by decide +kernel)
private theorem range1920 : Good 1920 96 := (join (join shard1920 shard1944) (join shard1968 shard1992))
private theorem shard2016 : Good 2016 24 := page (by decide +kernel)
private theorem shard2040 : Good 2040 24 := page (by decide +kernel)
private theorem shard2064 : Good 2064 24 := page (by decide +kernel)
private theorem shard2088 : Good 2088 24 := page (by decide +kernel)
private theorem range2016 : Good 2016 96 := (join (join shard2016 shard2040) (join shard2064 shard2088))
private theorem shard2112 : Good 2112 24 := page (by decide +kernel)
private theorem shard2136 : Good 2136 24 := page (by decide +kernel)
private theorem shard2160 : Good 2160 24 := page (by decide +kernel)
private theorem shard2184 : Good 2184 24 := page (by decide +kernel)
private theorem range2112 : Good 2112 96 := (join (join shard2112 shard2136) (join shard2160 shard2184))

theorem complete : Good 1632 576 :=
  (join (join range1632 (join range1728 range1824)) (join range1920 (join range2016 range2112)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock1A
