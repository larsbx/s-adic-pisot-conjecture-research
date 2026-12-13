import SAdicBrunBlockBase
namespace BrunBlock
def chunk0 : List (Int × Int × Int) := [(-3,2,3),(-3,3,3),(-2,0,3),(-2,1,3),(-2,2,2),(-2,2,3)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk0_ok : candidateCheck chunk0 = true := by decide
#print axioms chunk0_ok
end BrunBlock
