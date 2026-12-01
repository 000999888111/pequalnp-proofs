import PEqualNP.Library.NotProfileFirstDrop

namespace NotProfileFirstDrop

open NotProfileComposition

/-- Size sufficient to reverse d extension steps if a single additional NOT
always saved at most a factor q. The base case compares the two budgets directly. -/
def threshold (d s q : ℕ) :=
  q^(d+1) * (s+4*d) + ∑ i ∈ Finset.range d, q^(i+1) * (s+4*i)

theorem threshold_succ (d s q : ℕ) :
    threshold (d+1) s q = q * (threshold d (s+4) q + s) := by
  unfold threshold
  rw [Finset.sum_range_succ']
  have shifted : (∑ i ∈ Finset.range d, q^(i+1+1) * (s+4*(i+1))) =
      ∑ i ∈ Finset.range d, q * (q^(i+1)*(s+4+4*i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ q (i+1)]
    ring
  rw [shifted,← Finset.mul_sum,pow_succ q (d+1)]
  ring

/-- Unit saving factor. -/
theorem threshold_one (d s : ℕ) : threshold d s 1 = (d+1)*(s+2*d) := by
  induction d generalizing s with
  | zero => simp [threshold]
  | succ d ih => rw [threshold_succ,ih]; ring

private theorem threshold_ge (d s q : ℕ) (hq : 0 < q) : s ≤ threshold d s q := by
  have p : 1 ≤ q^(d+1) := Nat.one_le_pow _ _ hq
  have h := Nat.mul_le_mul_right (s+4*d) p
  simp only [one_mul] at h
  unfold threshold
  omega

private theorem relax {n k k' s s' : ℕ} {f : Rule n}
    (h : Budget f k s) (hk : k ≤ k') (hs : s ≤ s') : Budget f k' s' := by
  obtain ⟨C,valid,negs,size,eval⟩ := h
  exact ⟨C,valid,negs.trans hk,size.trans hs,eval⟩

/-- At the requested k-to-(k+1) comparison, one of at most d+1 total
monotone rules realizes the saving. Each extension adds one input. -/
theorem prescribedDrop (n k d s q : ℕ) (f : Rule n) (hq : 0 < q) (hf : Monotone f)
    (small : Budget f (k+d+1) s) (hard : ¬ Budget f k (threshold d s q)) :
    ∃ (m u : ℕ) (h : Rule m), n ≤ m ∧ m ≤ n+d ∧ Monotone h ∧
      Budget h (k+d+1-(m-n)) (s+4*(m-n)) ∧ Budget h (k+1) u ∧ ¬ Budget h k (q*u) := by
  induction d generalizing n s with
  | zero =>
    refine ⟨n,s,f,le_rfl,by omega,hf,by simpa using small,by simpa using small,?_⟩
    simpa [threshold] using hard
  | succ d ih =>
    obtain done | ⟨H,hm,cheap,back⟩ := stepWithBudget f hf small
    · exact (hard (relax done (Nat.zero_le _) (threshold_ge _ _ _ hq))).elim
    by_cases next : Budget H k (threshold d (s+4) q)
    · let u := threshold d (s+4) q + s
      refine ⟨n,u,f,le_rfl,by omega,hf,by simpa using small,back k _ next,?_⟩
      simpa only [threshold_succ,u] using hard
    · obtain ⟨m,u,h,lo,hi,mon,allGates,one,lower⟩ := ih (n+1) (s+4) H hm cheap next
      refine ⟨m,u,h,by omega,by omega,mon,?_,one,lower⟩
      apply relax allGates <;> omega

end NotProfileFirstDrop
