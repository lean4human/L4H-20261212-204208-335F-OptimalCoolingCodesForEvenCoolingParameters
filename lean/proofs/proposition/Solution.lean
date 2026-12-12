import Target

private abbrev CoolingSearch.Support (n : ℕ) := Finset (Fin n)

private abbrev CoolingSearch.Class (n : ℕ) := Finset (CoolingSearch.Support n)

private def CoolingSearch.sets {α : Type} [DecidableEq α] (items : List α) :
    List (Finset α) :=
  items.sublists.map List.toFinset

private theorem CoolingSearch.mem_sets {α : Type} [DecidableEq α] (items : List α)
    (cover : ∀ a, a ∈ items) (s : Finset α) : s ∈ CoolingSearch.sets items := by
  let chosen := items.filter fun a => a ∈ s
  have match_set : chosen.toFinset = s := by
    ext x
    simp [chosen, cover]
  apply List.mem_map.mpr
  exact ⟨chosen, List.mem_sublists.mpr List.filter_sublist, match_set⟩

private def CoolingSearch.classes (n w : ℕ) : List (CoolingSearch.Class n) :=
  CoolingSearch.sets ((CoolingSearch.sets (List.finRange n)).filter fun s => s.card = w)

private theorem CoolingSearch.mem_classes (n w : ℕ) (c : CoolingSearch.Class n)
    (weights : ∀ s ∈ c, s.card = w) : c ∈ CoolingSearch.classes n w := by
  let items := (CoolingSearch.sets (List.finRange n)).filter fun s => s.card = w
  let chosen := items.filter fun a => a ∈ c
  have match_set : chosen.toFinset = c := by
    ext s
    have listed := CoolingSearch.mem_sets (List.finRange n) (fun a => by simp) s
    simp [chosen, items, listed]
    exact weights s
  exact List.mem_map.mpr ⟨chosen, List.mem_sublists.mpr List.filter_sublist, match_set⟩

private def CoolingSearch.families (n w : ℕ) : (m : ℕ) → List (Fin m → CoolingSearch.Class n)
  | 0 => [Fin.elim0]
  | m + 1 => (CoolingSearch.classes n w).flatMap fun c =>
    (CoolingSearch.families n w m).map (Fin.cons c)

private theorem CoolingSearch.mem_families (n w m : ℕ)
    (f : Fin m → CoolingSearch.Class n) (weights : ∀ i s, s ∈ f i → s.card = w) : f ∈ CoolingSearch.families n w m := by
  induction m with
  | zero =>
    have h : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [CoolingSearch.families, h]
  | succ m ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, CoolingSearch.mem_classes n w _ (weights 0), List.mem_map.mpr ?_⟩
    refine ⟨fun i => f i.succ, ih _ (fun i => weights i.succ), ?_⟩
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i

private instance CoolingSearch.isCodeDecidable (n t w m : ℕ)
    (f : Fin m → CoolingSearch.Class n) : Decidable (EvenCPECC.IsCode n t w m f) := by
  unfold EvenCPECC.IsCode
  infer_instance

private def CoolingSearch.code? (n t w m : ℕ) : Option (Fin m → CoolingSearch.Class n) :=
  (CoolingSearch.families n w m).find? fun f => decide (EvenCPECC.IsCode n t w m f)

private theorem CoolingSearch.code?_sound {n t w m : ℕ} {f : Fin m → CoolingSearch.Class n}
    (h : CoolingSearch.code? n t w m = some f) : EvenCPECC.IsCode n t w m f := by
  unfold CoolingSearch.code? at h
  simpa using (List.find?_some h)

private theorem CoolingSearch.code?_complete {n t w m : ℕ} {f : Fin m → CoolingSearch.Class n}
    (h : EvenCPECC.IsCode n t w m f) : (CoolingSearch.code? n t w m).isSome := by
  unfold CoolingSearch.code?
  rw [List.isSome_find?]
  exact List.any_eq_true.mpr ⟨f, CoolingSearch.mem_families n w m f h.2.1, by simpa⟩

private theorem CoolingSearch.one_feasible {n t w : ℕ}
    (h : EvenCPECC.Admissible n t w) :
    EvenCPECC.IsCode n t w 1 (fun _ => Finset.univ.filter fun s => s.card = w) := by
  obtain ⟨ht, he, htw, hn⟩ := h
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i A mem
    exact (Finset.mem_filter.mp mem).2
  · intro i T size
    have enough : w ≤ ((Finset.univ : Finset (Fin n)) \ T).card := by
      rwa [Finset.card_sdiff_of_subset (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, size, Nat.le_sub_iff_add_le (by omega), add_comm]
    obtain ⟨A, asub, acard⟩ := Finset.exists_subset_card_eq enough
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, acard⟩, ?_⟩
    exact Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp (asub hb)).2 ha)
  · intro i j distinct
    exact (distinct (Subsingleton.elim i j)).elim

private theorem CoolingSearch.code_bound {n t w m : ℕ} {f : Fin m → CoolingSearch.Class n}
    (params : EvenCPECC.Admissible n t w) (h : EvenCPECC.IsCode n t w m f) :
    m ≤ Fintype.card (CoolingSearch.Support n) := by
  classical
  obtain ⟨ht, he, htw, hn⟩ := params
  obtain ⟨T, _, tcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using (show t ≤ n by omega))
  obtain ⟨hm, sizes, cools, separates⟩ := h
  choose word mem avoids using fun i => cools i T tcard
  have inj : Function.Injective word := by
    intro i j eq
    by_contra distinct
    have overlap := separates i j distinct (word i) (mem i) (word j) (mem j)
    rw [← eq, Finset.inter_self, sizes i (word i) (mem i)] at overlap
    omega
  simpa using Fintype.card_le_of_injective word inj

private def CoolingSearch.size (n t w : ℕ) : ℕ :=
  Nat.findGreatest (fun m => (CoolingSearch.code? n t w m).isSome)
    (Fintype.card (CoolingSearch.Support n))

private def CoolingSearch.best (n t w : ℕ) :
    Fin (CoolingSearch.size n t w) → CoolingSearch.Class n :=
  (CoolingSearch.code? n t w (CoolingSearch.size n t w)).getD (fun _ => ∅)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨CoolingSearch.size, CoolingSearch.best, ?_⟩
  intro n t w params
  have one := CoolingSearch.one_feasible params
  have found := Nat.findGreatest_spec (P := fun m => (CoolingSearch.code? n t w m).isSome)
    (CoolingSearch.code_bound params one)
    (CoolingSearch.code?_complete one)
  constructor
  · rcases eq : CoolingSearch.code? n t w (CoolingSearch.size n t w) with _ | family
    · change (CoolingSearch.code? n t w (CoolingSearch.size n t w)).isSome = true at found
      simp [eq] at found
    · simpa [CoolingSearch.best, eq] using CoolingSearch.code?_sound eq
  · intro m other good
    exact Nat.le_findGreatest (P := fun m => (CoolingSearch.code? n t w m).isSome)
      (CoolingSearch.code_bound params good)
      (CoolingSearch.code?_complete good)
