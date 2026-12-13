import SAdicBrunBlockBase
namespace BrunBlock
def chunk5 : List (Int × Int × Int) := [(1,-2,0),(1,-2,1),(1,-1,0),(1,0,-1),(1,0,0),(1,1,-2)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk5_ok : candidateCheck chunk5 = true := by decide
#print axioms chunk5_ok
end BrunBlock
