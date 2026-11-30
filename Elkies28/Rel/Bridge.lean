/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
/-
Bridge between the rows of the F₂ certificate (Elkies28.F2.rowsOf lits: one packed literal per row, 42-bit column ids) and
the rows of the relation data ((chunk).map (rowOf badSpec)): the kernel checks that every row of a slice of the certificate's
literals occurs, in order, among the rows of some chunks of the relation data (subB); then the rows of the certificate are
valid relations as soon as those of the relation data are.
(In the real data the entries of the certificate's rows are in descending id order: valid_of_subR.)
-/
import Mathlib
import Elkies28.F2.Basic
import Elkies28.Rel.BadCheck

namespace Elkies28.Rel

/-- Equality of two rows. -/
def eqRow : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq x y && eqRow xs ys

theorem eqRow_eq : ∀ {a b : List Nat}, eqRow a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqRow] at h
  | _ :: _, [], h => by simp [eqRow] at h
  | x :: xs, y :: ys, h => by
    simp only [eqRow, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eqRow_eq h.2]

/-- subB m l: every row of l occurs in m, in the same order (merge walk, structural recursion on m). -/
def subB : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | b :: m, a :: l => bif eqRow a b then subB m l else subB m (a :: l)

theorem subB_sound : ∀ (m l : List (List Nat)), subB m l = true → ∀ r ∈ l, r ∈ m
  | [], [], _ => fun r hr => by cases hr
  | [], _ :: _, h => by simp [subB] at h
  | _ :: _, [], _ => fun r hr => by cases hr
  | b :: m, a :: l, h => by
    intro r hr
    simp only [subB] at h
    cases hab : eqRow a b with
    | true =>
      rw [hab, cond_true] at h
      have e := eqRow_eq hab
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [e]
        exact List.Mem.head _
      · exact List.Mem.tail _ (subB_sound m l h r hr')
    | false =>
      rw [hab, cond_false] at h
      exact List.Mem.tail _ (subB_sound m (a :: l) h r hr)

/-- The j-th block of 256 elements of a list. -/
def sl : List Nat → Nat → List Nat
  | l, 0 => l.take 256
  | l, j + 1 => sl (l.drop 256) j

theorem mem_sl : ∀ (n : ℕ) (l : List Nat), l.length ≤ 256 * n → ∀ x ∈ l, ∃ j, j < n ∧ x ∈ sl l j
  | 0, l, h, x, hx => by
    cases l with
    | nil => cases hx
    | cons a t => simp at h
  | n + 1, l, h, x, hx => by
    have hx' : x ∈ l.take 256 ++ l.drop 256 := by
      rw [List.take_append_drop]
      exact hx
    rcases List.mem_append.mp hx' with h1 | h2
    · exact ⟨0, Nat.succ_pos n, h1⟩
    · have hl : (l.drop 256).length ≤ 256 * n := by
        rw [List.length_drop]
        omega
      obtain ⟨j, hj, hm⟩ := mem_sl n (l.drop 256) hl x h2
      exact ⟨j + 1, Nat.succ_lt_succ hj, hm⟩

theorem rowsOf_cons (x : Nat) (l : List Nat) : F2.rowsOf (x :: l) = F2.unpackRow x :: F2.rowsOf l := rfl

theorem rowsOf_eq_map (l : List Nat) : F2.rowsOf l = l.map F2.unpackRow := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [rowsOf_cons, ih, List.map_cons]

variable {V : Type*} [CommGroup V]

theorem all_nil {p : List Nat → Prop} : ∀ ws ∈ ([] : List (List Nat)), p ws := fun _ h => by cases h

theorem all_cons {p : List Nat → Prop} {a : List Nat} {l : List (List Nat)} (ha : p a) (hl : ∀ ws ∈ l, p ws) :
    ∀ ws ∈ a :: l, p ws := by
  intro ws h
  rcases List.mem_cons.mp h with rfl | h
  · exact ha
  · exact hl ws h

/-- A list of F2 rows consists of valid relations, if it is a subsequence of the rows of checked chunks of the relation data. -/
theorem valid_of_sub (cls : ℕ → V) (S : List (List Nat))
    (hS : ∀ ws ∈ S, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) (lits : List Nat)
    (h : subB (S.flatten.map (rowOf badSpec)) (F2.rowsOf lits) = true) :
    ∀ r ∈ F2.rowsOf lits, (r.map cls).prod = 1 := by
  intro r hr
  have h1 := subB_sound _ _ h r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
  obtain ⟨ws, hws, hw'⟩ := List.mem_flatten.mp hw
  exact hS ws hws _ (List.mem_map.mpr ⟨w, hw', rfl⟩)

/-- The same for F2 rows whose entries are stored in the reverse (descending) order. -/
theorem valid_of_subR (cls : ℕ → V) (S : List (List Nat))
    (hS : ∀ ws ∈ S, ∀ r ∈ ws.map (rowOf badSpec), (r.map cls).prod = 1) (lits : List Nat)
    (h : subB (S.flatten.map (rowOf badSpec)) ((F2.rowsOf lits).map List.reverse) = true) :
    ∀ r ∈ F2.rowsOf lits, (r.map cls).prod = 1 := by
  intro r hr
  have h1 := subB_sound _ _ h r.reverse (List.mem_map.mpr ⟨r, hr, rfl⟩)
  obtain ⟨w, hw, hw2⟩ := List.mem_map.mp h1
  obtain ⟨ws, hws, hw'⟩ := List.mem_flatten.mp hw
  have h2 := hS ws hws _ (List.mem_map.mpr ⟨w, hw', rfl⟩)
  rw [hw2] at h2
  first
    | (rw [← List.prod_reverse, ← List.map_reverse]; exact h2)
    | simpa [List.map_reverse, List.prod_reverse] using h2

/-- Glue the slices of 256 literals. -/
theorem rows_valid_of_slices (cls : ℕ → V) (lits : List Nat) (n : ℕ) (hlen : lits.length ≤ 256 * n)
    (h : ∀ j, j < n → ∀ r ∈ F2.rowsOf (sl lits j), (r.map cls).prod = 1) :
    ∀ r ∈ F2.rowsOf lits, (r.map cls).prod = 1 := by
  intro r hr
  rw [rowsOf_eq_map] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, hj, hxj⟩ := mem_sl n lits hlen x hx
  refine h j hj _ ?_
  rw [rowsOf_eq_map]
  exact List.mem_map.mpr ⟨x, hxj, rfl⟩

end Elkies28.Rel

#print axioms Elkies28.Rel.valid_of_sub
#print axioms Elkies28.Rel.valid_of_subR
#print axioms Elkies28.Rel.rows_valid_of_slices
