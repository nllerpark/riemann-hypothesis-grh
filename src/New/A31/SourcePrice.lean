-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.CentralBudget
import New.A30.ConductorShell

noncomputable section
namespace New.Data
open Finset Complex Fintype Matrix Filling
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end New.Data
