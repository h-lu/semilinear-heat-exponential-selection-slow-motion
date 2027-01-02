module

public import RigidityProof.Ends

/-!
## Contact sets, ties and the minimum of the adjusted entrance prices (§2)
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory HeatSelection
open scoped Classical ContDiff ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace HeatRigidity
variable {g : Geometry} {P : Problem g}

variable {k : ℕ} {φ ψ : H g → ℝ} {R : ℝ} {x b : H g}

theorem exit_least (hp : Model P) (hk : 8 ≤ k) (hb : b ∈ wells P) :
    IsLeast (exits P k b) (exitPrice P k b) :=
  ((ends_defined hp k hk).1 b hb).2

theorem entry_least (hp : Model P) (hk : 8 ≤ k) (hR : 0 ≤ R)
    (hx : x ∈ initialBall g R) (hb : b ∈ wells P) :
    IsLeast (entries P k R x b) (entryPrice P k R x b) :=
  (((ends_defined hp k hk).2.2 R hR).1 x hx b hb).2

theorem succeeds.below (hs : succeeds P k φ) (hb : b ∈ wells P) :
    φ b ≤ exitPrice P k b :=
  sub_nonneg.mp ((hs.2.2.2 b hb).2 ⟨b,mem_connectedComponentIn hb,rfl⟩)

theorem succeeds.contact (hs : succeeds P k φ) (hb : b ∈ wells P) :
    ∃ c ∈ connectedComponentIn (wells P) b, c ∈ exitLabels P k φ := by
  obtain ⟨c,hc,he⟩ := (hs.2.2.2 b hb).1
  exact ⟨c,hc,connectedComponentIn_subset _ _ hc,sub_eq_zero.mp he⟩

theorem succeeds.exit_nonempty (hs : succeeds P k φ) (hp : Model P) :
    (exitLabels P k φ).Nonempty := by
  obtain ⟨b,hb⟩ := hp.wells_nonempty
  obtain ⟨c,_,hc⟩ := hs.contact hb
  exact ⟨c,hc⟩

theorem succeeds.exit_compact (hs : succeeds P k φ) (hp : Model P) :
    IsCompact (exitLabels P k φ) :=
  hp.wells_compact.of_isClosed_subset (hp.wells_compact.isClosed.isClosed_eq
    (ends_defined hp k hs.1).2.1 hs.2.1) (fun _ h => h.1)

theorem succeeds.score_cont (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R) :
    ContinuousOn (fun z : H g × H g => score P k φ R z.1 z.2)
      (initialBall g R ×ˢ wells P) :=
  (((ends_defined hp k hs.1).2.2 R hR).2).add (hs.2.1.comp continuous_snd.continuousOn
    fun _ h => h.2)

theorem succeeds.score_cont_at (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R)
    (hx : x ∈ initialBall g R) : ContinuousOn (score P k φ R x) (wells P) :=
  (hs.score_cont hp hR).comp (f := fun z : H g => (x,z)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ he => ⟨hx,he⟩)

theorem succeeds.correct_least (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R)
    (hx : x ∈ initialBall g R) : IsLeast (score P k φ R x '' wells P) (correction P k φ R x) := by
  have hi := hp.wells_compact.image_of_continuousOn (hs.score_cont_at hp hR hx)
  have hn := hp.wells_nonempty.image (score P k φ R x)
  exact ⟨hi.sInf_mem hn,fun _ he => csInf_le hi.bddBelow he⟩

theorem succeeds.entrance_nonempty (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R)
    (hx : x ∈ initialBall g R) : (entranceLabels P k φ R x).Nonempty := by
  obtain ⟨b,hb,he⟩ := (hs.correct_least hp hR hx).1
  exact ⟨b,hb,he⟩

theorem succeeds.entrance_compact (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R)
    (hx : x ∈ initialBall g R) : IsCompact (entranceLabels P k φ R x) :=
  hp.wells_compact.of_isClosed_subset (hp.wells_compact.isClosed.isClosed_eq
    (hs.score_cont_at hp hR hx) continuousOn_const) (fun _ h => h.1)

theorem price_min_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {K : Set Y} {f : X → Y → ℝ} (hk : IsCompact K)
    (hf : ContinuousOn (fun z : X × Y => f z.1 z.2) (S ×ˢ K)) :
    ContinuousOn (fun x => sInf (f x '' K)) S := by
  let F : S → K → ℝ := fun x b => f x b
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hh : Continuous (Function.uncurry F) :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun z => ⟨z.1.2,z.2.2⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (isCompact_univ.continuous_sInf (f := F) hh).congr ?_
  intro x
  change sInf ((f x ∘ (Subtype.val : K → Y)) '' univ) = sInf (f x '' K)
  rw [image_comp,image_univ,Subtype.range_coe]

theorem succeeds.correction_cont (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R) :
    ContinuousOn (correction P k φ R) (initialBall g R) :=
  price_min_cont hp.wells_compact (hs.score_cont hp hR)

theorem succeeds.open_mismatch (hs : succeeds P k φ) (hp : Model P) (hR : 0 ≤ R) :
    ∃ O : Set (H g), IsOpen O ∧ ∀ x ∈ initialBall g R, x ∈ O ↔
      Disjoint (entranceLabels P k φ R x) (exitLabels P k φ) := by
  let K := exitLabels P k φ
  let F := fun x => sInf (score P k φ R x '' K)
  have hc : ContinuousOn (fun z : H g × H g => score P k φ R z.1 z.2)
      (initialBall g R ×ˢ K) :=
    (hs.score_cont hp hR).mono fun _ h => ⟨h.1,h.2.1⟩
  have hf : ContinuousOn F (initialBall g R) := price_min_cont (hs.exit_compact hp) hc
  have ho := isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (hs.correction_cont hp hR))
    (continuousOn_iff_continuous_domRestrict.mp hf)
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp ho
  refine ⟨O,hO,fun x hx => ?_⟩
  change (⟨x,hx⟩ : initialBall g R) ∈ Subtype.val ⁻¹' O ↔ _
  rw [he,Set.disjoint_left]
  change correction P k φ R x < F x ↔ _
  obtain ⟨c,hc',he',hm⟩ := (hs.exit_compact hp).exists_sInf_image_eq_and_le
    (hs.exit_nonempty hp) ((hs.score_cont_at hp hR hx).mono (fun _ h => h.1))
  unfold F K
  rw [he']
  constructor
  · intro h b hb hz
    exact (not_le_of_gt h) ((hm b hz).trans_eq hb.2)
  · intro h
    exact ((hs.correct_least hp hR hx).2 ⟨c,hc'.1,rfl⟩).lt_of_ne
      fun he'' => h ⟨hc'.1,he''.symm⟩ hc'

end HeatRigidity
