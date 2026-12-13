import SAdicBrunBlockBase
namespace BrunBlock
def chunk8 : List (Int × Int × Int) := [(3,-3,-2),(3,-3,-1),(3,-2,-3),(3,-2,-2),(3,-1,-3),(3,0,-3)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk8_ok : candidateCheck chunk8 = true := by decide
#print axioms chunk8_ok
end BrunBlock
