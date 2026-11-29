import OMAStatements.S_mo_392206
import Mathlib

open Filter OMA.S_mo_392206
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_392206.main := by
  intro X I _ S _ hcov hdir hS hcont
  have hm (i j : I) (h : i ≤ j) (y : S i) :
      map (Subtype.val : S i → X) (𝓝 y) ≤ map (Subtype.val : S j → X) (𝓝 (Set.inclusion (hS h) y)) := by
    calc map (Subtype.val : S i → X) (𝓝 y) = map (Subtype.val : S j → X) (map (Set.inclusion (hS h)) (𝓝 y)) := by rw [Filter.map_map]; rfl
      _ ≤ _ := map_mono (hcont i j h).continuousAt
  refine ⟨fun x => let ⟨i, hi⟩ := hcov x; ⟨i, ⟨x, hi⟩, rfl, (Filter.map_pure Subtype.val ⟨x, hi⟩).symm.trans_le (map_mono (pure_le_nhds _))⟩,
    fun _ _ _ hfg ⟨i, y, hy, hg⟩ => ⟨i, y, hy, hfg.trans hg⟩,
    fun _ _ _ ⟨i, y, hy, hf⟩ ⟨j, z, hz, hg⟩ => ?_,
    fun f x => ⟨fun ⟨i, y, hy, hf⟩ => ⟨i, y, hy, hf (by simp [mem_map]), ?_⟩,
      fun ⟨i, y, hy, hmem, hc⟩ => ⟨i, y, hy, ?_⟩⟩⟩
  · obtain ⟨k, hik, hjk⟩ := hdir i j
    have hz' : Set.inclusion (hS hjk) z = Set.inclusion (hS hik) y := Subtype.ext (hz.trans hy.symm)
    exact ⟨k, Set.inclusion (hS hik) y, hy, sup_le (hf.trans (hm i k hik y)) (hg.trans (hz' ▸ hm j k hjk z))⟩
  · rw [Tendsto]
    calc map (liftToStage y) f ≤ map (liftToStage y) (map Subtype.val (𝓝 y)) := map_mono hf
      _ = 𝓝 y := by rw [Filter.map_map, show liftToStage y ∘ (Subtype.val : S i → X) = id from funext fun t => by simp [liftToStage, t.2], map_id]
  · have hr : (Subtype.val : S i → X) ∘ liftToStage y =ᶠ[f] id := hmem.mono fun t ht => by simp [liftToStage, ht]
    have ht := map_mono (m := (Subtype.val : S i → X)) hc
    rwa [Filter.map_map, map_congr hr, map_id] at ht
