/-
Copyright (c) 2026 Nicholas Holden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Holden
-/
import OwfProvability.Unprovability
import OwfProvability.Provability

/-!
# Main theorem: provability characterization of io-one-wayness

**Theorem.** Assume KPT witnessing and the PRG hypothesis (the latter follows from
`E ⊄ io-SIZE[2^{εn}]` by Impagliazzo–Wigderson). Then for every polynomial-time `f`:

  `True₀` proves no member of `InvAvg(f)`  ⟺  `f` is an io strongly one-way function.

The (⇐) direction uses only KPT (`invAvgUnprovable_of_ioStrongOWF`), and the (⇒) direction only the
PRG hypothesis (`invAvg_provable_of_not_ioStrongOWF`).

**Corollary.** If `f` is *universal for one-wayness* (`UniversalForOWF f`: whenever some io-OWF
exists, `f` is one), then: io-OWFs exist ⟺ `True₀` proves no member of `InvAvg(f)`.

Levin's universal function, Yao-amplified, has this property (Levin 1987; Yao 1982), and it is
*explicit*: that is where the corollary gets its content. `UniversalForOWF f` is classically
satisfiable by a non-explicit choice of `f` (`exists_universalForOWF`, a deliberate vacuity flag in
`OwfProvability.Guards`). The explicit instantiation is planned, not done.
-/

namespace OwfProvability

/-- **Main theorem.** -/
theorem invAvgUnprovable_iff_ioStrongOWF (hKPT : KPTWitnessing) (hPRG : PRGHypothesis)
    {f : Word → Word} (hf : FP₁ f) : InvAvgUnprovable f hf ↔ IoStrongOWF f := by
  constructor
  · intro hun
    by_contra h
    exact invAvg_provable_of_not_ioStrongOWF hPRG hf h hun
  · intro howf
    exact invAvgUnprovable_of_ioStrongOWF hKPT howf

/-- `f` is universal for io-one-wayness. -/
def UniversalForOWF (f : Word → Word) : Prop := IoOWFExists → IoStrongOWF f

/-- **Corollary.** For a universal `f`: io-OWFs exist iff `True₀` proves no member of
`InvAvg(f)`. -/
theorem ioOWFExists_iff_invAvgUnprovable (hKPT : KPTWitnessing) (hPRG : PRGHypothesis)
    {f : Word → Word} (hf : FP₁ f) (hU : UniversalForOWF f) :
    IoOWFExists ↔ InvAvgUnprovable f hf := by
  rw [invAvgUnprovable_iff_ioStrongOWF hKPT hPRG hf]
  exact ⟨hU, fun h => ⟨f, h⟩⟩

end OwfProvability
