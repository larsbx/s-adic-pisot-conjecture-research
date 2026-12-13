import SAdicBrunBlockBase
namespace BrunBlock
def chunk6 : List (Int × Int × Int) := [(1,1,-1),(1,2,-2),(1,3,-3),(1,3,-2),(2,-3,0),(2,-2,-1)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk6_ok : candidateCheck chunk6 = true := by decide
#print axioms chunk6_ok
end BrunBlock
