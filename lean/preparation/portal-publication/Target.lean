import Mathlib

/-- Evaluate a list of arcs by applying each arc to the current image. -/
def CameronArcWord.eval {n : ℕ} (w : List (Fin n × Fin n)) : Fin n → Fin n :=
  w.foldl (fun (f : Fin n → Fin n) (e : Fin n × Fin n) =>
    fun x => if f x = e.1 then e.2 else f x) id

/-- A semigroup word is a nonempty list of allowed arcs. -/
def CameronArcWord.IsWord {n : ℕ} (E : Fin n → Fin n → Prop)
    (w : List (Fin n × Fin n)) : Prop :=
  w ≠ [] ∧ ∀ e ∈ w, E e.1 e.2

/-- A single polynomial bound for all arc-generated transformations. -/
def wishpool_target_prop : Prop :=
  ∃ C k : ℕ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (E : Fin n → Fin n → Prop), (∀ u, ¬ E u u) →
        ∀ (α : Fin n → Fin n),
          (∃ w : List (Fin n × Fin n),
            CameronArcWord.IsWord E w ∧ CameronArcWord.eval w = α) →
          ∃ w : List (Fin n × Fin n),
            CameronArcWord.IsWord E w ∧ CameronArcWord.eval w = α ∧
              w.length ≤ C * n ^ k
