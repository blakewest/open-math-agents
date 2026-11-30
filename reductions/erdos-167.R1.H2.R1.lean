import OMAReductions.R_erdos_167_R1

-- Reduction erdos-167.R1.H2.R1 of step erdos-167.R1.H2
-- Credit: @blakewest

open SimpleGraph OMA.S_erdos_167

namespace OMA.R_erdos_167_R1_H2_R1

/-- Pairing intersecting members of a finite family gives this covering bound. -/
def H1 : Prop :=
  ∀ {A B : Type} [DecidableEq A] [DecidableEq B]
    (s : A → Finset B) (S : Finset A) (k : ℕ),
    (∀ a ∈ S, (s a).Nonempty) →
    (∀ T ⊆ S, (T : Set A).Pairwise (fun a b => Disjoint (s a) (s b)) → T.card ≤ k) →
    ∃ F : Finset B, 2 * F.card ≤ S.card + k ∧ F ⊆ S.biUnion s ∧
      ∀ a ∈ S, ∃ e ∈ F, e ∈ s a

/-- The remaining Tuza case has more than three times the packing bound in triangles. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k → 3 * k < (G.cliqueFinset 3).card →
    (∀ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T → T.card ≤ k) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2 * k ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3

-- uses note #718730
lemma mem_triangleEdges {V : Type} [DecidableEq V] {t : Finset V} {u v : V} :
    s(u,v) ∈ t.sym2.filter (fun e => ¬ e.IsDiag) ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v := by
  simp [Sym2.mk_isDiag_iff, and_assoc]

-- uses note #718730
lemma triangle_inter_le_one_of_disjoint {V : Type} [DecidableEq V] {t u : Finset V}
    (hd : Disjoint (t.sym2.filter (fun e => ¬ e.IsDiag))
      (u.sym2.filter (fun e => ¬ e.IsDiag))) : (t ∩ u).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  by_contra hn
  obtain ⟨hat, hau⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbt, hbu⟩ := Finset.mem_inter.mp hb
  exact Finset.disjoint_left.mp hd (mem_triangleEdges.mpr ⟨hat, hbt, hn⟩)
    (mem_triangleEdges.mpr ⟨hau, hbu, hn⟩)

-- uses note #718730
theorem main : H1 → H2 → OMA.R_erdos_167_R1.H2 := by
  intro h1 h2 V _ _ G k hk hpack
  classical
  by_cases hsize : (G.cliqueFinset 3).card ≤ 3 * k
  · let S := G.cliqueFinset 3
    have hNE (t : Finset V) (ht : t ∈ S) :
        (t.sym2.filter (fun e => ¬ e.IsDiag)).Nonempty := by
      have htcl := mem_cliqueFinset_iff.mp ht
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by rw [htcl.card_eq]; decide)
      exact ⟨s(a,b), mem_triangleEdges.mpr ⟨ha, hb, hab⟩⟩
    have hbound (T : Finset (Finset V)) (hT : T ⊆ S)
        (hp : (T : Set (Finset V)).Pairwise (fun a b =>
          Disjoint (a.sym2.filter (fun e => ¬ e.IsDiag))
            (b.sym2.filter (fun e => ¬ e.IsDiag)))) : T.card ≤ k :=
      hpack T ⟨fun _ ht => mem_cliqueFinset_iff.mp (hT ht),
        fun _ ht _ hu hne => triangle_inter_le_one_of_disjoint (hp ht hu hne)⟩
    obtain ⟨F, hF, hsub, hhit⟩ :=
      h1 (A := Finset V) (B := Sym2 V)
        (fun t : Finset V => t.sym2.filter (fun e : Sym2 V => ¬ e.IsDiag)) S k hNE hbound
    refine ⟨F, by dsimp [S] at hF; omega, ?_, ?_⟩
    · intro e he
      obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp (hsub he)
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv, huv⟩ := mem_triangleEdges.mp het
        exact (mem_cliqueFinset_iff.mp ht).isClique hu hv huv
    · intro t ht
      have htG : G.IsNClique 3 t := ht.mono (deleteEdges_le _)
      obtain ⟨e, he, het⟩ := hhit t (mem_cliqueFinset_iff.mpr htG)
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv, huv⟩ := mem_triangleEdges.mp het
        exact (deleteEdges_adj.mp (ht.isClique hu hv huv)).2 he
  · exact h2 G k hk (Nat.lt_of_not_ge hsize) hpack

end OMA.R_erdos_167_R1_H2_R1
