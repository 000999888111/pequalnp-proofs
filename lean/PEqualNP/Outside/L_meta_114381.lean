import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114381_aux

-- Frontier engine adapted from checked L_meta_23956 in this repository.

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def truthMask : Nat := 2 ^ 21 - 1

def negD (d w : Nat) : Nat := (w ^^^ truthMask) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section runConstruction
variable {d y : Nat}

lemma Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
lemma Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
lemma Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
lemma Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

lemma Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end runConstruction

lemma mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

lemma nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

lemma keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

lemma run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

lemma zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

lemma truthMask_bit (i : Nat) : truthMask.testBit i = decide (i < 21) := by
  rw [truthMask, Nat.testBit_two_pow_sub_one]

lemma negD_const {d : Nat} (hd : d &&& truthMask = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

lemma binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

lemma binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

lemma avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

lemma avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

lemma negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

lemma andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

lemma orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

lemma pull_one {d Y k ws} (hd : d &&& truthMask = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

lemma pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

lemma reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& truthMask = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

lemma reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& truthMask = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

lemma runD_bits {d y s ws} (hd : d &&& truthMask = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : truthMask.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : truthMask.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

lemma runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

lemma getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

lemma coversP_ok {d T s : Nat} (hd : d &&& truthMask = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

lemma nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

lemma nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

lemma nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

lemma nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

lemma span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

lemma range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD truthMask (w.getD i 0) acc) truthMask
  | .or  => g.inputs.foldr (fun i acc => orD truthMask (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => truthMask | i :: _ => negD truthMask (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

lemma gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 21)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : truthMask.testBit r = true := by simp [truthMask_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

lemma execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 21)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

lemma execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach truthMask roots p bank →
      (∀ v ∈ w, Avail truthMask bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach truthMask roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail truthMask bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail truthMask bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach truthMask roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail truthMask bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD truthMask a truthMask &&& truthMask = a &&& truthMask := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD truthMask a 0 &&& truthMask = a &&& truthMask := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail truthMask (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD truthMask false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD truthMask true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases truthMask.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD truthMask (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def roots : List Nat := [1193300, 80382, 155263, 303006, 1634279, 2035704, 2093056]
def target : Nat := 1427456
def goal : Nat := target &&& truthMask

def pairs : List (Nat × Nat) := [
  (7, 15), (13, 16), (19, 15), (7, 11), (6, 20), (3, 11), (19, 20),
  (0, 14), (19, 16), (6, 11), (17, 20), (3, 16), (9, 11), (13, 14),
  (8, 20), (2, 11), (13, 20), (17, 14), (5, 11), (19, 18), (0, 15),
  (3, 18), (1, 11), (12, 18), (17, 18), (9, 18), (1, 14), (0, 16),
  (8, 11), (4, 11), (10, 20), (19, 14), (5, 16), (8, 18), (10, 11),
  (1, 15), (5, 14), (12, 15), (13, 15), (0, 18), (0, 20), (1, 16),
  (3, 14), (7, 16), (7, 18), (8, 16), (9, 15), (10, 14), (12, 11),
  (17, 16), (19, 11)]

def data_3_0 : List (List Nat) := [
  [6270, 909214, 1576928],
  [80382, 303006, 1076832],
  [1193300, 1574912, 2093056],
  [1194014, 1576928, 2093056],
  [1194110, 1576928, 2097054],
  [1194110, 1634182, 2035704],
  [1195358, 1576928, 2095134],
  [1195390, 1576928, 2095134],
  [1195486, 1576928, 2095134],
  [1195550, 1576928, 2095614],
  [1195550, 1632742, 2035704],
  [1195870, 1576928, 2095134]]

def data_4_0 : List (List Nat) := [
  [2048, 1193300, 1576928, 2093056],
  [2054, 1193300, 1576928, 2093056],
  [2072, 1193300, 1576928, 2093056],
  [3680, 80382, 450462, 1193300],
  [3680, 227838, 303006, 1193300],
  [3711, 6558, 1193300, 1576928],
  [4095, 6174, 1193300, 1576928],
  [6174, 520223, 1193300, 2093056],
  [6174, 903851, 1576928, 2093056],
  [6174, 1191936, 1576928, 2093056],
  [6174, 1193300, 1576928, 2093056],
  [6174, 1193300, 1576928, 2095134]]

def data_4_1 : List (List Nat) := [
  [6174, 1195358, 1576928, 2093056],
  [6174, 1195390, 1576928, 2093056],
  [6174, 1195486, 1576928, 2093056],
  [6174, 1195870, 1576928, 2093056],
  [6238, 1193300, 1576928, 2093056],
  [6270, 303006, 901120, 1576928],
  [6270, 303006, 1196031, 1576928],
  [6270, 909214, 1634279, 2035704],
  [6270, 1191936, 1576928, 2097054],
  [6270, 1191936, 1634182, 2035704],
  [6270, 1193300, 1576832, 2093056],
  [6270, 1193300, 1576928, 2095134]]

def data_4_2 : List (List Nat) := [
  [6430, 1193300, 1576928, 2093056],
  [6558, 155263, 901120, 1576928],
  [6558, 155263, 1196031, 1576928],
  [6558, 1193300, 1576544, 2093056],
  [6558, 1193300, 1576928, 2093440],
  [6558, 1193300, 1576928, 2095134],
  [7198, 1193300, 1576928, 2093056],
  [7454, 1193300, 1576928, 2093056],
  [7710, 80382, 901120, 1576928],
  [7710, 80382, 1196031, 1576928],
  [7710, 1191936, 1576928, 2095614],
  [7710, 1191936, 1632742, 2035704]]

def data_4_3 : List (List Nat) := [
  [7710, 1193300, 1575392, 2093056],
  [7710, 1193300, 1576928, 2095134],
  [10726, 155256, 303006, 1261054],
  [14686, 1193300, 1576928, 2093056],
  [20064, 80382, 303006, 1058112],
  [20064, 80382, 303006, 1058116],
  [36742, 80382, 155256, 1490910],
  [79902, 1193300, 1576928, 2093056],
  [80358, 155256, 303006, 1193300],
  [80382, 134776, 1507230, 1634279],
  [80382, 155160, 1490910, 1634279],
  [80382, 155166, 1490910, 1576928]]

def data_4_4 : List (List Nat) := [
  [80382, 155232, 303006, 903851],
  [80382, 155232, 303006, 1191936],
  [80382, 155232, 303006, 1193280],
  [80382, 155232, 303006, 1193300],
  [80382, 155232, 1193300, 1490910],
  [80382, 155232, 1193300, 1794145],
  [80382, 155236, 303006, 1193300],
  [80382, 155248, 303006, 1193300],
  [80382, 155252, 303006, 1193300],
  [80382, 155256, 302982, 1193300],
  [80382, 155256, 303006, 1077092],
  [80382, 155256, 1490846, 1634279]]

def data_4_5 : List (List Nat) := [
  [80382, 155263, 303006, 903840],
  [80382, 155263, 303006, 1077088],
  [80382, 155263, 303006, 1193311],
  [80382, 155263, 577414, 2035704],
  [80382, 155263, 903818, 1576928],
  [80382, 155263, 909214, 1576928],
  [80382, 155263, 1193333, 1576928],
  [80382, 155263, 1490846, 1634272],
  [80382, 155263, 1490910, 1634176],
  [80382, 303006, 1076839, 2097144],
  [80382, 303006, 1077088, 1193300],
  [80382, 303006, 1077092, 1193300]]

def data_4_6 : List (List Nat) := [
  [80382, 303006, 1077095, 2096760],
  [80382, 303006, 1193300, 1941919],
  [80382, 303006, 1212024, 1634279],
  [80382, 303006, 1212031, 1634272],
  [80382, 303006, 1212287, 1633888],
  [80382, 1193300, 1576448, 2093056],
  [80382, 1195550, 1576928, 2093056],
  [138334, 1193300, 1576928, 2093056],
  [153630, 1193300, 1576928, 2093056],
  [155232, 303006, 1193300, 2016769],
  [155263, 303006, 584166, 2035704],
  [155263, 303006, 903338, 1576928]]

def data_4_7 : List (List Nat) := [
  [155263, 303006, 1193813, 1576928],
  [155263, 303006, 1248760, 1632742],
  [155263, 303006, 1248760, 2095590],
  [155263, 1193300, 1575296, 2093056],
  [155263, 1194398, 1576928, 2093056],
  [301086, 1193300, 1576928, 2093056],
  [303006, 1193300, 1575008, 2093056],
  [303006, 1194110, 1576928, 2093056],
  [1193300, 1195358, 1576928, 2093056],
  [1193300, 1576928, 2090977, 2093056],
  [1193300, 1576928, 2093056, 2095134],
  [1193300, 1632262, 2035704, 2093056]]

def data_4_8 : List (List Nat) := [
  [1193300, 1634279, 2033688, 2093056],
  [1194014, 1634279, 2035704, 2093056],
  [1194110, 1634279, 2035704, 2097054],
  [1195358, 1634279, 2035704, 2095134],
  [1195390, 1634279, 2035704, 2095134],
  [1195486, 1634279, 2035704, 2095134],
  [1195550, 1634279, 2035704, 2095614],
  [1195870, 1634279, 2035704, 2095134]]

def data_5_0 : List (List Nat) := [
  [31, 80382, 155263, 303006, 1193300],
  [97, 80382, 155263, 1193300, 1576928],
  [1537, 155263, 303006, 1193300, 1576928],
  [2054, 1193300, 1634279, 2035704, 2093056],
  [2072, 1193300, 1634279, 2035704, 2093056],
  [2144, 303006, 1193300, 1576928, 2093056],
  [2150, 303006, 1193300, 1576928, 2093056],
  [2168, 303006, 1193300, 1576928, 2093056],
  [2432, 155263, 1193300, 1576928, 2093056],
  [2438, 155263, 1193300, 1576928, 2093056],
  [2438, 155263, 1193300, 1630208, 2035704],
  [2456, 155263, 1193300, 1576928, 2093056]]

def data_5_1 : List (List Nat) := [
  [2528, 7710, 1193300, 1576928, 2093056],
  [3584, 80382, 1193300, 1576928, 2093056],
  [3590, 80382, 1193300, 1576928, 2093056],
  [3608, 80382, 1193300, 1576928, 2093056],
  [3680, 6558, 1193300, 1576928, 2093056],
  [3680, 80382, 151552, 303006, 1193300],
  [3711, 6558, 1193300, 1634279, 2035704],
  [3711, 80382, 303006, 1193300, 1576928],
  [3968, 6270, 1193300, 1576928, 2093056],
  [3968, 80382, 155263, 1490910, 2093056],
  [4095, 6174, 1193300, 1634279, 2035704],
  [4095, 6270, 303006, 1193300, 1576928]]

def data_5_2 : List (List Nat) := [
  [4095, 6558, 155263, 1193300, 1576928],
  [4095, 7710, 80382, 1193300, 1576928],
  [6174, 6270, 1193300, 1576928, 2093056],
  [6174, 6558, 1193300, 1576928, 2093056],
  [6174, 7710, 1193300, 1576928, 2093056],
  [6174, 61447, 1193300, 1634279, 2093056],
  [6174, 80382, 1193300, 1576928, 2093056],
  [6174, 155263, 1193300, 1576928, 2093056],
  [6174, 303006, 1193300, 1576928, 2093056],
  [6174, 462872, 1193300, 2035704, 2093056],
  [6174, 903851, 1634279, 2035704, 2093056],
  [6174, 1191936, 1634279, 2035704, 2093056]]

def data_5_3 : List (List Nat) := [
  [6174, 1193300, 1576928, 1634279, 2093056],
  [6174, 1193300, 1576928, 2035704, 2093056],
  [6174, 1193300, 1576928, 2093056],
  [6174, 1193300, 1630208, 1634279, 2035704],
  [6174, 1193300, 1634279, 2035704, 2093056],
  [6174, 1193300, 1634279, 2035704, 2095134],
  [6174, 1195358, 1634279, 2035704, 2093056],
  [6174, 1195390, 1634279, 2035704, 2093056],
  [6174, 1195486, 1634279, 2035704, 2093056],
  [6174, 1195870, 1634279, 2035704, 2093056],
  [6238, 1193300, 1634279, 2035704, 2093056],
  [6270, 6558, 1193300, 1576928, 2093056]]

def data_5_4 : List (List Nat) := [
  [6270, 7710, 1193300, 1576928, 2093056],
  [6270, 36742, 1193300, 1576928, 2093056],
  [6270, 36742, 1193300, 1630208, 2035704],
  [6270, 266136, 1193300, 1576928, 2093056],
  [6270, 303006, 520223, 1193300, 2093056],
  [6270, 303006, 901120, 1634279, 2035704],
  [6270, 303006, 903851, 1576928, 2093056],
  [6270, 303006, 1191936, 1576928, 2093056],
  [6270, 303006, 1193300, 1576928, 2093056],
  [6270, 303006, 1193300, 1576928, 2094420],
  [6270, 303006, 1193300, 1576928, 2095230],
  [6270, 303006, 1193300, 1576928, 2095614]]

def data_5_5 : List (List Nat) := [
  [6270, 303006, 1193300, 1576928, 2097054],
  [6270, 303006, 1193300, 1576928, 2097120],
  [6270, 303006, 1193300, 1576928, 2097144],
  [6270, 303006, 1193300, 1634182, 2035704],
  [6270, 303006, 1193300, 1634272, 2035704],
  [6270, 303006, 1195390, 1576928, 2093056],
  [6270, 303006, 1196031, 1634279, 2035704],
  [6270, 303006, 1490910, 1576928, 2093056],
  [6270, 450462, 1193300, 1634279, 2035704],
  [6270, 1191936, 1634279, 2035704, 2097054],
  [6270, 1193300, 1490910, 1576928, 2093056],
  [6270, 1193300, 1576928, 1794145, 2093056]]

def data_5_6 : List (List Nat) := [
  [6270, 1193300, 1576928, 2093056, 2097054],
  [6270, 1193300, 1634182, 2035704, 2093056],
  [6270, 1193300, 1634279, 2035608, 2093056],
  [6270, 1193300, 1634279, 2035704, 2095134],
  [6430, 1193300, 1634279, 2035704, 2093056],
  [6558, 7710, 1193300, 1576928, 2093056],
  [6558, 20071, 1193300, 1576928, 2093056],
  [6558, 20071, 1193300, 1630208, 2035704],
  [6558, 134776, 1193300, 1576928, 2093056],
  [6558, 151552, 155263, 1193300, 1576928],
  [6558, 155263, 520223, 1193300, 2093056],
  [6558, 155263, 576163, 2035704, 2093056]]

def data_5_7 : List (List Nat) := [
  [6558, 155263, 901120, 1634279, 2035704],
  [6558, 155263, 903851, 1576928, 2093056],
  [6558, 155263, 1191936, 1576928, 2093056],
  [6558, 155263, 1193300, 1576928, 1630208],
  [6558, 155263, 1193300, 1576928, 2093056],
  [6558, 155263, 1193300, 1576928, 2094420],
  [6558, 155263, 1193300, 1576928, 2095518],
  [6558, 155263, 1193300, 1576928, 2095614],
  [6558, 155263, 1193300, 1576928, 2097054],
  [6558, 155263, 1193300, 1576928, 2097120],
  [6558, 155263, 1193300, 1576928, 2097144],
  [6558, 155263, 1193300, 1632646, 2035704]]

def data_5_8 : List (List Nat) := [
  [6558, 155263, 1193300, 1632742, 2035704],
  [6558, 155263, 1193300, 1634182, 2035704],
  [6558, 155263, 1193300, 1634272, 2035704],
  [6558, 155263, 1193300, 1708016, 2093056],
  [6558, 155263, 1195486, 1576928, 2093056],
  [6558, 155263, 1196031, 1634279, 2035704],
  [6558, 155263, 1208320, 1634279, 2035704],
  [6558, 155263, 1209684, 1634279, 2035704],
  [6558, 155263, 1520988, 2035704, 2093056],
  [6558, 1193300, 1212287, 1576928, 2093056],
  [6558, 1193300, 1576928, 1941888, 2093056],
  [6558, 1193300, 1576928, 2093056, 2096767]]

def data_5_9 : List (List Nat) := [
  [6558, 1193300, 1633895, 2035704, 2093056],
  [6558, 1193300, 1634279, 2035320, 2093056],
  [6558, 1193300, 1634279, 2035704, 2093440],
  [6558, 1193300, 1634279, 2035704, 2095134],
  [7198, 1193300, 1634279, 2035704, 2093056],
  [7454, 1193300, 1634279, 2035704, 2093056],
  [7582, 155263, 1193300, 1576928, 2093056],
  [7710, 10726, 1193300, 1576928, 2093056],
  [7710, 10726, 1193300, 1630208, 2035704],
  [7710, 68088, 1193300, 1576928, 2093056],
  [7710, 80382, 520223, 1193300, 2093056],
  [7710, 80382, 854696, 1634279, 2093056]]

def data_5_10 : List (List Nat) := [
  [7710, 80382, 901120, 1634279, 2035704],
  [7710, 80382, 903851, 1576928, 2093056],
  [7710, 80382, 1191936, 1576928, 2093056],
  [7710, 80382, 1193300, 1576928, 2093056],
  [7710, 80382, 1193300, 1576928, 2094420],
  [7710, 80382, 1193300, 1576928, 2095614],
  [7710, 80382, 1193300, 1576928, 2096670],
  [7710, 80382, 1193300, 1576928, 2097054],
  [7710, 80382, 1193300, 1576928, 2097120],
  [7710, 80382, 1193300, 1576928, 2097144],
  [7710, 80382, 1193300, 1585124, 2093056],
  [7710, 80382, 1193300, 1632742, 2035704]]

def data_5_11 : List (List Nat) := [
  [7710, 80382, 1193300, 1634272, 2035704],
  [7710, 80382, 1195870, 1576928, 2093056],
  [7710, 80382, 1196031, 1634279, 2035704],
  [7710, 80382, 1242455, 1634279, 2093056],
  [7710, 1191936, 1634279, 2035704, 2095614],
  [7710, 1193300, 1261054, 1576928, 2093056],
  [7710, 1193300, 1576928, 2016769, 2093056],
  [7710, 1193300, 1576928, 2093056, 2095614],
  [7710, 1193300, 1632742, 2035704, 2093056],
  [7710, 1193300, 1634279, 2034168, 2093056],
  [7710, 1193300, 1634279, 2035704, 2095134],
  [7966, 80382, 1193300, 1576928, 2093056]]

def data_5_12 : List (List Nat) := [
  [10630, 155263, 1193300, 1634182, 2035704],
  [10720, 155263, 303006, 1193300, 1634272],
  [10726, 80382, 155256, 303006, 1193300],
  [10726, 155256, 303006, 1193300, 1634279],
  [10726, 155263, 303006, 1193300, 1634272],
  [10726, 155263, 303006, 1248760, 2093056],
  [10726, 155263, 303006, 1261054, 2097144],
  [10726, 155263, 1193300, 1634182, 2035704],
  [14686, 1193300, 1634279, 2035704, 2093056],
  [14718, 303006, 1193300, 1576928, 2093056],
  [14814, 155263, 1193300, 1576928, 2093056],
  [20064, 80382, 155256, 303006, 1193300]]

def data_5_13 : List (List Nat) := [
  [20064, 80382, 155263, 303006, 1193300],
  [20064, 80382, 303006, 1193300, 1634272],
  [20064, 80382, 303006, 1193300, 1634279],
  [20071, 80382, 155256, 303006, 1193300],
  [20071, 80382, 303006, 1058116, 2097144],
  [20071, 80382, 303006, 1093574, 2035704, 2093056],
  [20071, 80382, 303006, 1193300, 1634272],
  [20071, 80382, 450462, 1193300, 2035704],
  [20071, 227838, 303006, 1193300, 2035704],
  [22654, 303006, 1193300, 1634279, 2035704],
  [35206, 155263, 1193300, 1632742, 2035704],
  [36736, 80382, 155263, 1193300, 1634272]]

def data_5_14 : List (List Nat) := [
  [36742, 80382, 155256, 303006, 1193300],
  [36742, 80382, 155256, 1193300, 1634279],
  [36742, 80382, 155263, 1193300, 1634272],
  [36742, 80382, 155263, 1490910, 2097144],
  [36742, 153726, 1193300, 1634279, 2035704],
  [36742, 155263, 1193300, 1632742, 2035704],
  [61447, 80382, 155263, 1193300, 1634182],
  [61447, 153726, 303006, 1193300, 1634279],
  [61447, 155263, 303006, 1193300, 1632742],
  [68088, 155263, 303006, 1445848, 1634279, 2093056],
  [79902, 1193300, 1634279, 2035704, 2093056],
  [79998, 303006, 1193300, 1576928, 2093056]]

def data_5_15 : List (List Nat) := [
  [80286, 155263, 1193300, 1576928, 2093056],
  [80286, 155263, 1193300, 1576928, 2097054],
  [80286, 155263, 1193300, 1634182, 2035704],
  [80352, 155263, 303006, 1193300, 2093056],
  [80352, 155263, 303006, 1193300, 2097120],
  [80358, 155263, 303006, 1193300, 2097144],
  [80376, 155263, 303006, 1193300, 1634272],
  [80382, 134776, 303006, 1077095, 2093056],
  [80382, 134776, 303006, 1208320, 1634279],
  [80382, 134776, 303006, 1209684, 1634279],
  [80382, 134776, 450462, 1193300, 1634279],
  [80382, 134776, 1193300, 1634182, 2035704]]

def data_5_16 : List (List Nat) := [
  [80382, 138846, 1193300, 1576928, 2093056],
  [80382, 151160, 303006, 1193300, 1634279],
  [80382, 153726, 303006, 1193300, 1576928],
  [80382, 155160, 303006, 1193300, 1634279],
  [80382, 155166, 155263, 1193300, 1576928],
  [80382, 155166, 303006, 1193300, 1576928],
  [80382, 155166, 1193300, 1576928, 2093056],
  [80382, 155166, 1193300, 1576928, 2097054],
  [80382, 155166, 1212287, 1634279, 2035704],
  [80382, 155166, 1490910, 1634279, 2035704],
  [80382, 155232, 155263, 303006, 1193300],
  [80382, 155232, 303006, 1193300]]

def data_5_17 : List (List Nat) := [
  [80382, 155232, 303006, 1193300, 1576928],
  [80382, 155232, 303006, 1193300, 1634279],
  [80382, 155232, 303006, 1193300, 2035704],
  [80382, 155232, 303006, 1193300, 2093056],
  [80382, 155232, 303006, 1193300, 2097120],
  [80382, 155239, 303006, 1193300, 2097144],
  [80382, 155255, 303006, 1193300, 2097144],
  [80382, 155256, 303000, 1193300, 1634279],
  [80382, 155256, 303006, 462872, 1193300],
  [80382, 155256, 303006, 903851, 1634279],
  [80382, 155256, 303006, 1058116, 1634279],
  [80382, 155256, 303006, 1181008, 1634279]]

def data_5_18 : List (List Nat) := [
  [80382, 155256, 303006, 1191936, 1634279],
  [80382, 155256, 303006, 1193296, 1634279],
  [80382, 155256, 303006, 1193300, 1576928],
  [80382, 155256, 303006, 1193300, 1634272],
  [80382, 155256, 303006, 1193300, 1634279],
  [80382, 155256, 303006, 1193300, 1769463],
  [80382, 155256, 303006, 1193300, 2097127],
  [80382, 155256, 303006, 1212284, 1634279],
  [80382, 155256, 303006, 1261054, 1634279],
  [80382, 155256, 303006, 1490910, 1634279],
  [80382, 155256, 1193300, 1490910, 1634279],
  [80382, 155256, 1193300, 1634279, 1794145]]

def data_5_19 : List (List Nat) := [
  [80382, 155260, 303006, 1193300, 1634279],
  [80382, 155263, 302976, 1193300, 2093056],
  [80382, 155263, 302976, 1193300, 2097120],
  [80382, 155263, 302982, 1193300, 2097144],
  [80382, 155263, 303000, 1193300, 1634272],
  [80382, 155263, 303006, 462879, 1193300],
  [80382, 155263, 303006, 901120, 1576928],
  [80382, 155263, 303006, 903848, 1634279],
  [80382, 155263, 303006, 903851, 1634272],
  [80382, 155263, 303006, 903851, 2097120],
  [80382, 155263, 303006, 1058112, 1634272],
  [80382, 155263, 303006, 1058116, 1634272]]

def data_5_20 : List (List Nat) := [
  [80382, 155263, 303006, 1060839, 2035704],
  [80382, 155263, 303006, 1077095, 2097144],
  [80382, 155263, 303006, 1109991, 2035704, 2093056],
  [80382, 155263, 303006, 1181008, 1634272],
  [80382, 155263, 303006, 1191936, 1634272],
  [80382, 155263, 303006, 1191936, 2097120],
  [80382, 155263, 303006, 1193280, 2097120],
  [80382, 155263, 303006, 1193296, 1634272],
  [80382, 155263, 303006, 1193300, 1593312],
  [80382, 155263, 303006, 1193300, 1632736],
  [80382, 155263, 303006, 1193300, 1633888],
  [80382, 155263, 303006, 1193300, 1634176]]

def data_5_21 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634272],
  [80382, 155263, 303006, 1193300, 1634276],
  [80382, 155263, 303006, 1193300, 1728480],
  [80382, 155263, 303006, 1193300, 1769456],
  [80382, 155263, 303006, 1193300, 1769460],
  [80382, 155263, 303006, 1193300, 2095584],
  [80382, 155263, 303006, 1193300, 2096736],
  [80382, 155263, 303006, 1193300, 2097024],
  [80382, 155263, 303006, 1193300, 2097120],
  [80382, 155263, 303006, 1193300, 2097124],
  [80382, 155263, 303006, 1193300, 2097136],
  [80382, 155263, 303006, 1193300, 2097140]]

def data_5_22 : List (List Nat) := [
  [80382, 155263, 303006, 1193303, 1634279],
  [80382, 155263, 303006, 1196031, 1576928],
  [80382, 155263, 303006, 1212280, 1634279],
  [80382, 155263, 303006, 1212287, 1634272],
  [80382, 155263, 303006, 1261054, 1634272],
  [80382, 155263, 303006, 1490910, 1634272],
  [80382, 155263, 303006, 1511416, 1634279, 2093056],
  [80382, 155263, 450462, 1193300, 1576928],
  [80382, 155263, 462969, 1193300, 2035704],
  [80382, 155263, 520223, 1193300, 2097054],
  [80382, 155263, 903818, 1634279, 2035704],
  [80382, 155263, 903851, 1490910, 1576928, 2093056]]

def data_5_23 : List (List Nat) := [
  [80382, 155263, 903851, 1576928, 2097054],
  [80382, 155263, 903851, 1634182, 2035704],
  [80382, 155263, 909214, 1634279, 2035704],
  [80382, 155263, 1058052, 1634182, 2035704],
  [80382, 155263, 1058116, 1634182, 2035704],
  [80382, 155263, 1181008, 1634182, 2035704],
  [80382, 155263, 1191936, 1576928, 2097054],
  [80382, 155263, 1191936, 1634182, 2035704],
  [80382, 155263, 1193236, 1576928, 2097054],
  [80382, 155263, 1193236, 1634182, 2035704],
  [80382, 155263, 1193300, 1490910, 1634272],
  [80382, 155263, 1193300, 1490910, 2097120]]

def data_5_24 : List (List Nat) := [
  [80382, 155263, 1193300, 1576832, 1634182],
  [80382, 155263, 1193300, 1576832, 2093056],
  [80382, 155263, 1193300, 1576832, 2097054],
  [80382, 155263, 1193300, 1576928, 1634182],
  [80382, 155263, 1193300, 1576928, 1900446],
  [80382, 155263, 1193300, 1576928, 2095518],
  [80382, 155263, 1193300, 1576928, 2096670],
  [80382, 155263, 1193300, 1576928, 2097024],
  [80382, 155263, 1193300, 1576928, 2097030],
  [80382, 155263, 1193300, 1576928, 2097048],
  [80382, 155263, 1193300, 1576928, 2097054],
  [80382, 155263, 1193300, 1576928, 2097118]]

def data_5_25 : List (List Nat) := [
  [80382, 155263, 1193300, 1585124, 2097054],
  [80382, 155263, 1193300, 1632646, 2035704],
  [80382, 155263, 1193300, 1634176, 2035704],
  [80382, 155263, 1193300, 1634182, 2035608],
  [80382, 155263, 1193300, 1634182, 2035704],
  [80382, 155263, 1193300, 1634182, 2047996],
  [80382, 155263, 1193300, 1634246, 2035704],
  [80382, 155263, 1193300, 1634272, 1794145],
  [80382, 155263, 1193300, 1708016, 2097054],
  [80382, 155263, 1193300, 1720308, 2097054],
  [80382, 155263, 1193300, 1769366, 2035704],
  [80382, 155263, 1193300, 1769430, 2035704]]

def data_5_26 : List (List Nat) := [
  [80382, 155263, 1193300, 1794145, 2097120],
  [80382, 155263, 1193333, 1634279, 2035704],
  [80382, 155263, 1212190, 1634279, 2035704],
  [80382, 155263, 1212287, 1634182, 2035704],
  [80382, 155263, 1261054, 1634182, 2035704],
  [80382, 155263, 1490846, 1576928, 2093056],
  [80382, 155263, 1490846, 1634279, 2097144],
  [80382, 155263, 1490910, 1576928, 2094420],
  [80382, 155263, 1490910, 1576928, 2097054],
  [80382, 155263, 1490910, 1634182, 2035704],
  [80382, 155263, 1490910, 1634279, 2097048],
  [80382, 155263, 1490910, 2035704, 2097030]]

def data_5_27 : List (List Nat) := [
  [80382, 155263, 1507230, 1634279, 2035704],
  [80382, 302622, 1193300, 1576928, 2093056],
  [80382, 303006, 903851, 1077095, 2035704, 2093056],
  [80382, 303006, 903851, 1212287, 1576928, 2093056],
  [80382, 303006, 1076839, 2035704, 2093056],
  [80382, 303006, 1077095, 1193300, 2097144],
  [80382, 303006, 1077095, 2035704, 2094420],
  [80382, 303006, 1193300, 1212280, 1634279],
  [80382, 303006, 1193300, 1212284, 1634279],
  [80382, 303006, 1193300, 1212287, 1634272],
  [80382, 303006, 1193300, 1576544, 2093056],
  [80382, 303006, 1193300, 1576928, 2093440]]

def data_5_28 : List (List Nat) := [
  [80382, 303006, 1193300, 1576928, 2095230],
  [80382, 303006, 1193300, 1576928, 2096670],
  [80382, 303006, 1193300, 1576928, 2096736],
  [80382, 303006, 1193300, 1576928, 2096760],
  [80382, 303006, 1193300, 1633888, 2035704],
  [80382, 303006, 1193300, 1634272, 1941888],
  [80382, 303006, 1193300, 1634279, 1941895],
  [80382, 303006, 1193300, 1941888, 2097120],
  [80382, 303006, 1203839, 1634279, 2035704, 2093056],
  [80382, 303006, 1212031, 1634279, 2097144],
  [80382, 303006, 1212287, 1634279, 2096760],
  [80382, 1193300, 1195870, 1576928, 2093056]]

def data_5_29 : List (List Nat) := [
  [80382, 1193300, 1576928, 1941888, 2097054],
  [80382, 1193300, 1576928, 2089441, 2093056],
  [80382, 1193300, 1576928, 2093056, 2096670],
  [80382, 1193300, 1633798, 2035704, 2093056],
  [80382, 1193300, 1634182, 1941888, 2035704],
  [80382, 1193300, 1634279, 2035224, 2093056],
  [80382, 1195550, 1634279, 2035704, 2093056],
  [134776, 227838, 303006, 1193300, 1634279],
  [138334, 1193300, 1634279, 2035704, 2093056],
  [138366, 303006, 1193300, 1576928, 2093056],
  [153630, 1193300, 1634279, 2035704, 2093056],
  [153726, 155263, 303006, 1193300, 1576928]]

def data_5_30 : List (List Nat) := [
  [153726, 303006, 462872, 1193300, 2035704],
  [153726, 303006, 903851, 1634279, 2035704],
  [153726, 303006, 1058116, 1634279, 2035704],
  [153726, 303006, 1181008, 1634279, 2035704],
  [153726, 303006, 1191936, 1634279, 2035704],
  [153726, 303006, 1192276, 1634279, 2035704],
  [153726, 303006, 1193300, 1576928, 1634279],
  [153726, 303006, 1193300, 1576928, 2035704],
  [153726, 303006, 1193300, 1576928, 2093056],
  [153726, 303006, 1193300, 1576928, 2095614],
  [153726, 303006, 1193300, 1634279, 2035704],
  [153726, 303006, 1193300, 1769463, 2035704]]

def data_5_31 : List (List Nat) := [
  [153726, 303006, 1211774, 1634279, 2035704],
  [153726, 303006, 1212287, 1634279, 2035704],
  [153726, 303006, 1261054, 1634279, 2035704],
  [153726, 303006, 1490910, 1634279, 2035704],
  [153726, 1193300, 1634279, 1794145, 2035704],
  [154750, 303006, 1193300, 1634279, 2035704],
  [155256, 303006, 1193300, 1634279, 2016769],
  [155263, 227838, 303006, 1193300, 1576928],
  [155263, 301470, 1193300, 1576928, 2093056],
  [155263, 301470, 1193300, 1576928, 2095614],
  [155263, 301470, 1193300, 1632742, 2035704],
  [155263, 303006, 464409, 1193300, 2035704]]

def data_5_32 : List (List Nat) := [
  [155263, 303006, 520223, 1193300, 2095614],
  [155263, 303006, 903338, 1634279, 2035704],
  [155263, 303006, 903851, 1248760, 1634279, 2093056],
  [155263, 303006, 903851, 1261054, 1576928, 2093056],
  [155263, 303006, 903851, 1576928, 2095614],
  [155263, 303006, 903851, 1632742, 2035704],
  [155263, 303006, 915966, 1634279, 2035704],
  [155263, 303006, 1057092, 1632742, 2035704],
  [155263, 303006, 1058116, 1632742, 2035704],
  [155263, 303006, 1128958, 1634279, 2035704, 2093056],
  [155263, 303006, 1181008, 1632742, 2035704],
  [155263, 303006, 1191936, 1576928, 2095614]]

def data_5_33 : List (List Nat) := [
  [155263, 303006, 1191936, 1632742, 2035704],
  [155263, 303006, 1192276, 1576928, 2095614],
  [155263, 303006, 1192276, 1632742, 2035704],
  [155263, 303006, 1193300, 1575392, 1632742],
  [155263, 303006, 1193300, 1575392, 2093056],
  [155263, 303006, 1193300, 1575392, 2095614],
  [155263, 303006, 1193300, 1576928, 1632742],
  [155263, 303006, 1193300, 1576928, 1702398],
  [155263, 303006, 1193300, 1576928, 2095230],
  [155263, 303006, 1193300, 1576928, 2095518],
  [155263, 303006, 1193300, 1576928, 2095584],
  [155263, 303006, 1193300, 1576928, 2095590]]

def data_5_34 : List (List Nat) := [
  [155263, 303006, 1193300, 1576928, 2095608],
  [155263, 303006, 1193300, 1576928, 2095614],
  [155263, 303006, 1193300, 1576928, 2096638],
  [155263, 303006, 1193300, 1632646, 2035704],
  [155263, 303006, 1193300, 1632736, 2035704],
  [155263, 303006, 1193300, 1632742, 2034168],
  [155263, 303006, 1193300, 1632742, 2035704],
  [155263, 303006, 1193300, 1633766, 2035704],
  [155263, 303006, 1193300, 1634272, 2016769],
  [155263, 303006, 1193300, 1708016, 2095614],
  [155263, 303006, 1193300, 1767926, 2035704],
  [155263, 303006, 1193300, 1768950, 2035704]]

def data_5_35 : List (List Nat) := [
  [155263, 303006, 1193300, 2016769, 2097120],
  [155263, 303006, 1193813, 1634279, 2035704],
  [155263, 303006, 1210750, 1634279, 2035704],
  [155263, 303006, 1212287, 1632742, 2035704],
  [155263, 303006, 1247736, 1634279, 2093056],
  [155263, 303006, 1248760, 1634279, 2094420],
  [155263, 303006, 1248760, 1634279, 2095614],
  [155263, 303006, 1261054, 1632742, 2035704],
  [155263, 303006, 1261054, 2035704, 2095590],
  [155263, 303006, 1276414, 1634279, 2035704],
  [155263, 303006, 1490910, 1576928, 2095614],
  [155263, 303006, 1490910, 1632742, 2035704]]

def data_5_36 : List (List Nat) := [
  [155263, 1193300, 1195486, 1576928, 2093056],
  [155263, 1193300, 1576928, 1794145, 2095614],
  [155263, 1193300, 1576928, 2016769, 2097054],
  [155263, 1193300, 1576928, 2090593, 2093056],
  [155263, 1193300, 1576928, 2093056, 2095518],
  [155263, 1193300, 1632646, 2035704, 2093056],
  [155263, 1193300, 1632742, 1794145, 2035704],
  [155263, 1193300, 1634182, 2016769, 2035704],
  [155263, 1193300, 1634279, 2034072, 2093056],
  [155263, 1194398, 1634279, 2035704, 2093056],
  [301086, 1193300, 1634279, 2035704, 2093056],
  [303006, 1193300, 1195390, 1576928, 2093056]]

def data_5_37 : List (List Nat) := [
  [303006, 1193300, 1576928, 1941888, 2095614],
  [303006, 1193300, 1576928, 2090881, 2093056],
  [303006, 1193300, 1576928, 2093056, 2095230],
  [303006, 1193300, 1632358, 2035704, 2093056],
  [303006, 1193300, 1632742, 1941888, 2035704],
  [303006, 1193300, 1634279, 1943425, 2035704],
  [303006, 1193300, 1634279, 2033784, 2093056],
  [303006, 1194110, 1634279, 2035704, 2093056],
  [1193300, 1195358, 1634279, 2035704, 2093056],
  [1193300, 1634279, 2035704, 2090977, 2093056],
  [1193300, 1634279, 2035704, 2093056, 2095134]]

def data_6_0 : List (List Nat) := [
  [7, 80382, 155263, 303006, 1193300, 1634279],
  [97, 80382, 155263, 1193300, 1634279, 2035704],
  [1537, 155263, 303006, 1193300, 1634279, 2035704],
  [2150, 303006, 1193300, 1634279, 2035704, 2093056],
  [2168, 303006, 1193300, 1634279, 2035704, 2093056],
  [2438, 155263, 1193300, 1634279, 2035704, 2093056],
  [2456, 155263, 1193300, 1634279, 2035704, 2093056],
  [2528, 80382, 155263, 303006, 1193300, 2093056],
  [2528, 155263, 303006, 1193300, 1576928, 2093056],
  [3590, 80382, 1193300, 1634279, 2035704, 2093056],
  [3608, 80382, 1193300, 1634279, 2035704, 2093056],
  [3680, 80382, 155263, 303006, 1193300, 2093056]]

def data_6_1 : List (List Nat) := [
  [3680, 80382, 303006, 1193300, 1576928, 2093056],
  [3711, 80382, 303006, 1193300, 1634279, 2035704],
  [3968, 80382, 155263, 303006, 1193300, 2093056],
  [3968, 80382, 155263, 1193300, 1576928, 2093056],
  [4071, 80382, 155263, 303006, 1193300, 2035704],
  [4095, 6270, 303006, 1193300, 1634279, 2035704],
  [4095, 6558, 155263, 1193300, 1634279, 2035704],
  [4095, 7710, 80382, 1193300, 1634279, 2035704],
  [4095, 80382, 155263, 303006, 1193300, 1576928],
  [6174, 6270, 1193300, 1634279, 2035704, 2093056],
  [6174, 6558, 1193300, 1634279, 2035704, 2093056],
  [6174, 7710, 1193300, 1634279, 2035704, 2093056]]

def data_6_2 : List (List Nat) := [
  [6174, 80382, 1193300, 1634279, 2035704, 2093056],
  [6174, 155263, 1193300, 1634279, 2035704, 2093056],
  [6174, 303006, 1193300, 1634279, 2035704, 2093056],
  [6174, 1193300, 1634279, 2035704, 2093056],
  [6270, 6558, 1193300, 1634279, 2035704, 2093056],
  [6270, 7710, 1193300, 1634279, 2035704, 2093056],
  [6270, 36742, 1193300, 1634279, 2035704, 2093056],
  [6270, 61447, 303006, 1193300, 1634279, 2093056],
  [6270, 80382, 303006, 1193300, 1576928, 2093056],
  [6270, 151552, 303006, 1193300, 1634279, 2035704],
  [6270, 155263, 303006, 1193300, 1576928, 2093056],
  [6270, 266136, 1193300, 1634279, 2035704, 2093056]]

def data_6_3 : List (List Nat) := [
  [6270, 303006, 462872, 1193300, 2035704, 2093056],
  [6270, 303006, 903851, 1634279, 2035704, 2093056],
  [6270, 303006, 1191936, 1634279, 2035704, 2093056],
  [6270, 303006, 1193300, 1576928, 1634279, 2093056],
  [6270, 303006, 1193300, 1576928, 2035704, 2093056],
  [6270, 303006, 1193300, 1576928, 2093056],
  [6270, 303006, 1193300, 1630208, 1634279, 2035704],
  [6270, 303006, 1193300, 1634279, 2035704, 2093056],
  [6270, 303006, 1193300, 1634279, 2035704, 2094420],
  [6270, 303006, 1193300, 1634279, 2035704, 2095230],
  [6270, 303006, 1193300, 1634279, 2035704, 2095614],
  [6270, 303006, 1193300, 1634279, 2035704, 2097054]]

def data_6_4 : List (List Nat) := [
  [6270, 303006, 1193300, 1634279, 2035704, 2097144],
  [6270, 303006, 1195390, 1634279, 2035704, 2093056],
  [6270, 303006, 1490910, 1634279, 2035704, 2093056],
  [6270, 1193300, 1490910, 1634279, 2035704, 2093056],
  [6270, 1193300, 1634279, 1794145, 2035704, 2093056],
  [6270, 1193300, 1634279, 2035704, 2093056, 2097054],
  [6558, 7710, 1193300, 1634279, 2035704, 2093056],
  [6558, 20071, 1193300, 1634279, 2035704, 2093056],
  [6558, 61447, 155263, 1193300, 1634279, 2093056],
  [6558, 80382, 155263, 1193300, 1576928, 2093056],
  [6558, 134776, 1193300, 1634279, 2035704, 2093056],
  [6558, 151552, 155263, 1193300, 1634279, 2035704]]

def data_6_5 : List (List Nat) := [
  [6558, 155263, 303006, 1193300, 1576928, 2093056],
  [6558, 155263, 462872, 1193300, 2035704, 2093056],
  [6558, 155263, 903851, 1634279, 2035704, 2093056],
  [6558, 155263, 1058116, 1634279, 2035704, 2093056],
  [6558, 155263, 1191936, 1634279, 2035704, 2093056],
  [6558, 155263, 1193300, 1576928, 1634279, 2093056],
  [6558, 155263, 1193300, 1576928, 2035704, 2093056],
  [6558, 155263, 1193300, 1576928, 2093056],
  [6558, 155263, 1193300, 1630208, 1634279, 2035704],
  [6558, 155263, 1193300, 1634279, 2035704, 2093056],
  [6558, 155263, 1193300, 1634279, 2035704, 2094420],
  [6558, 155263, 1193300, 1634279, 2035704, 2095518]]

def data_6_6 : List (List Nat) := [
  [6558, 155263, 1193300, 1634279, 2035704, 2095614],
  [6558, 155263, 1193300, 1634279, 2035704, 2097054],
  [6558, 155263, 1193300, 1634279, 2035704, 2097144],
  [6558, 155263, 1193300, 1769463, 2035704, 2093056],
  [6558, 155263, 1195486, 1634279, 2035704, 2093056],
  [6558, 155263, 1212287, 1634279, 2035704, 2093056],
  [6558, 155263, 1261054, 1634279, 2035704, 2093056],
  [6558, 1193300, 1212287, 1634279, 2035704, 2093056],
  [6558, 1193300, 1634279, 1941888, 2035704, 2093056],
  [6558, 1193300, 1634279, 2035704, 2093056, 2096767],
  [7582, 155263, 1193300, 1634279, 2035704, 2093056],
  [7710, 10726, 1193300, 1634279, 2035704, 2093056]]

def data_6_7 : List (List Nat) := [
  [7710, 61447, 80382, 1193300, 1634279, 2093056],
  [7710, 68088, 1193300, 1634279, 2035704, 2093056],
  [7710, 80382, 155263, 1193300, 1576928, 2093056],
  [7710, 80382, 303006, 1193300, 1576928, 2093056],
  [7710, 80382, 462872, 1193300, 2035704, 2093056],
  [7710, 80382, 903851, 1634279, 2035704, 2093056],
  [7710, 80382, 1181008, 1634279, 2035704, 2093056],
  [7710, 80382, 1191936, 1634279, 2035704, 2093056],
  [7710, 80382, 1193300, 1576928, 1634279, 2093056],
  [7710, 80382, 1193300, 1576928, 2035704, 2093056],
  [7710, 80382, 1193300, 1576928, 2093056],
  [7710, 80382, 1193300, 1630208, 1634279, 2035704]]

def data_6_8 : List (List Nat) := [
  [7710, 80382, 1193300, 1634279, 2035704, 2093056],
  [7710, 80382, 1193300, 1634279, 2035704, 2094420],
  [7710, 80382, 1193300, 1634279, 2035704, 2095614],
  [7710, 80382, 1193300, 1634279, 2035704, 2096670],
  [7710, 80382, 1193300, 1634279, 2035704, 2097054],
  [7710, 80382, 1193300, 1634279, 2035704, 2097144],
  [7710, 80382, 1193300, 1634279, 2047996, 2093056],
  [7710, 80382, 1195870, 1634279, 2035704, 2093056],
  [7710, 80382, 1212287, 1634279, 2035704, 2093056],
  [7710, 80382, 1261054, 1634279, 2035704, 2093056],
  [7710, 1193300, 1261054, 1634279, 2035704, 2093056],
  [7710, 1193300, 1634279, 2016769, 2035704, 2093056]]

def data_6_9 : List (List Nat) := [
  [7710, 1193300, 1634279, 2035704, 2093056, 2095614],
  [7966, 80382, 1193300, 1634279, 2035704, 2093056],
  [10726, 68088, 155263, 303006, 1193300, 2093056],
  [10726, 80382, 155263, 303006, 1193300, 2097144],
  [10726, 155263, 303006, 1193300, 1576928, 2093056],
  [10726, 155263, 303006, 1193300, 1630208, 2035704],
  [10726, 155263, 303006, 1193300, 1634279, 2097144],
  [10726, 155263, 303006, 1261054, 2035704, 2093056],
  [10726, 155263, 1193300, 1634279, 2035704, 2097054],
  [14718, 303006, 1193300, 1634279, 2035704, 2093056],
  [14814, 155263, 1193300, 1634279, 2035704, 2093056],
  [18987, 80382, 303006, 1193300, 1634279, 2035704, 2093056]]

def data_6_10 : List (List Nat) := [
  [20071, 68088, 303006, 1193300, 1634279, 2035704, 2093056],
  [20071, 80382, 134776, 303006, 1193300, 2093056],
  [20071, 80382, 151552, 303006, 1193300, 2035704],
  [20071, 80382, 155263, 303006, 1193300, 2097144],
  [20071, 80382, 303006, 1058116, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1058116, 2035704, 2093056],
  [20071, 80382, 303006, 1181008, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1191936, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1193300, 1576928, 2093056],
  [20071, 80382, 303006, 1193300, 1630208, 2035704],
  [20071, 80382, 303006, 1193300, 1630208, 2035704, 2093056],
  [20071, 80382, 303006, 1193300, 1634279, 2035704, 2093056]]

def data_6_11 : List (List Nat) := [
  [20071, 80382, 303006, 1193300, 1634279, 2097144],
  [20071, 80382, 303006, 1193300, 1941888, 2035704, 2093056],
  [20071, 80382, 303006, 1212279, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1212287, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1261054, 1634279, 2035704, 2093056],
  [20071, 80382, 303006, 1490910, 1634279, 2035704, 2093056],
  [24191, 80382, 303006, 1193300, 1634279, 2035704, 2093056],
  [36742, 80382, 155263, 266136, 1193300, 2093056],
  [36742, 80382, 155263, 303006, 1193300, 2097144],
  [36742, 80382, 155263, 1193300, 1576928, 2093056],
  [36742, 80382, 155263, 1193300, 1630208, 2035704],
  [36742, 80382, 155263, 1193300, 1634279, 2097144]]

def data_6_12 : List (List Nat) := [
  [36742, 80382, 155263, 1490910, 2035704, 2093056],
  [36742, 155263, 1193300, 1634279, 2035704, 2095614],
  [61447, 80382, 155263, 1193300, 1634279, 2097054],
  [61447, 155263, 303006, 1193300, 1634279, 2095614],
  [67754, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1058116, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1181008, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1181008, 1634279, 2093056],
  [68088, 155263, 303006, 1191936, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1193300, 1576928, 2093056],
  [68088, 155263, 303006, 1193300, 1634279, 2016769, 2093056],
  [68088, 155263, 303006, 1193300, 1634279, 2031616, 2093056]]

def data_6_13 : List (List Nat) := [
  [68088, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1212287, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1261052, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1261054, 1634279, 2035704, 2093056],
  [68088, 155263, 303006, 1490910, 1634279, 2035704, 2093056],
  [72190, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [76286, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [79998, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [79998, 303006, 1193300, 1634279, 2035704, 2093056],
  [80286, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80286, 155263, 1193300, 1634279, 2035704, 2093056],
  [80286, 155263, 1193300, 1634279, 2035704, 2097054]]

def data_6_14 : List (List Nat) := [
  [80358, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80358, 155263, 303006, 1193300, 2035704, 2093056],
  [80376, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80376, 155263, 303006, 1193300, 1634279, 2093056],
  [80376, 155263, 303006, 1193300, 1634279, 2097144],
  [80380, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80380, 155263, 303006, 1193300, 1634279, 2093056],
  [80382, 134776, 151552, 303006, 1193300, 1634279],
  [80382, 134776, 303006, 1193300, 1576928, 2093056],
  [80382, 134776, 303006, 1212287, 1634279, 2093056],
  [80382, 134776, 1193300, 1634279, 2035704, 2097054],
  [80382, 138846, 1193300, 1634279, 2035704, 2093056]]

def data_6_15 : List (List Nat) := [
  [80382, 151167, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 151552, 155263, 303006, 1193300, 1576928],
  [80382, 153726, 303006, 1193300, 1634279, 2035704],
  [80382, 153726, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155166, 155263, 1193300, 1634279, 2035704],
  [80382, 155166, 303006, 1193300, 1634279, 2035704],
  [80382, 155166, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155166, 1193300, 1634279, 2035704, 2093056],
  [80382, 155166, 1193300, 1634279, 2035704, 2097054],
  [80382, 155239, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155239, 303006, 1193300, 2035704, 2093056],
  [80382, 155255, 303006, 1193300, 1634279, 2035704, 2093056]]

def data_6_16 : List (List Nat) := [
  [80382, 155255, 303006, 1193300, 2035704, 2093056],
  [80382, 155256, 155263, 303006, 1193300, 1634279],
  [80382, 155256, 303006, 1193300, 1634279],
  [80382, 155256, 303006, 1193300, 1634279, 2035704],
  [80382, 155256, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155256, 303006, 1193300, 1634279, 2093056],
  [80382, 155256, 303006, 1193300, 1634279, 2097144],
  [80382, 155263, 266136, 1193300, 1576928, 2093056],
  [80382, 155263, 266136, 1490910, 1634279, 2093056],
  [80382, 155263, 297610, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 298910, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 301470, 1193300, 1634279, 2035704, 2093056]]

def data_6_17 : List (List Nat) := [
  [80382, 155263, 302622, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 302982, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 302982, 1193300, 2035704, 2093056],
  [80382, 155263, 303000, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303000, 1193300, 1634279, 2093056],
  [80382, 155263, 303000, 1193300, 1634279, 2097144],
  [80382, 155263, 303006, 462872, 1193300, 2097144],
  [80382, 155263, 303006, 520223, 1193300, 2093056],
  [80382, 155263, 303006, 576163, 2035704, 2093056],
  [80382, 155263, 303006, 854696, 1634279, 2093056],
  [80382, 155263, 303006, 901120, 1634279, 2035704],
  [80382, 155263, 303006, 903851, 1193300, 1576928, 2093056]]

def data_6_18 : List (List Nat) := [
  [80382, 155263, 303006, 903851, 1576928, 2093056],
  [80382, 155263, 303006, 903851, 1634279, 2097144],
  [80382, 155263, 303006, 1049920, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1056768, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1057024, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1058116, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1058116, 1634279, 2097144],
  [80382, 155263, 303006, 1060326, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1060326, 2035704, 2093056],
  [80382, 155263, 303006, 1062228, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1077095, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1077095, 2035704, 2093056]]

def data_6_19 : List (List Nat) := [
  [80382, 155263, 303006, 1093574, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1093574, 2035704, 2093056],
  [80382, 155263, 303006, 1129982, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1179648, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1180672, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1181008, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1181008, 1634279, 2097144],
  [80382, 155263, 303006, 1183608, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1183608, 1634279, 2093056],
  [80382, 155263, 303006, 1185108, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1187904, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1189204, 1634279, 2035704, 2093056]]

def data_6_20 : List (List Nat) := [
  [80382, 155263, 303006, 1191936, 1576928, 2093056],
  [80382, 155263, 303006, 1191936, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1191936, 1634279, 2097144],
  [80382, 155263, 303006, 1192276, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193044, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193236, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193284, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193296, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193296, 1634279, 2097144],
  [80382, 155263, 303006, 1193300, 1576928, 1630208],
  [80382, 155263, 303006, 1193300, 1576928, 2093056],
  [80382, 155263, 303006, 1193300, 1576928, 2094420]]

def data_6_21 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1576928, 2095614],
  [80382, 155263, 303006, 1193300, 1576928, 2097054],
  [80382, 155263, 303006, 1193300, 1576928, 2097120],
  [80382, 155263, 303006, 1193300, 1576928, 2097144],
  [80382, 155263, 303006, 1193300, 1585124, 2093056],
  [80382, 155263, 303006, 1193300, 1632742, 2035704],
  [80382, 155263, 303006, 1193300, 1632742, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1633895, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634182, 2035704],
  [80382, 155263, 303006, 1193300, 1634182, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634272],
  [80382, 155263, 303006, 1193300, 1634272, 1634279]]

def data_6_22 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634272, 2035704],
  [80382, 155263, 303006, 1193300, 1634272, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634272, 2093056],
  [80382, 155263, 303006, 1193300, 1634272, 2097144],
  [80382, 155263, 303006, 1193300, 1634279, 2034168, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035320, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035608, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035680, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2088960],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2056184],
  [80382, 155263, 303006, 1193300, 1634279, 2084857, 2093056]]

def data_6_23 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634279, 2093048],
  [80382, 155263, 303006, 1193300, 1634279, 2095608],
  [80382, 155263, 303006, 1193300, 1634279, 2096760],
  [80382, 155263, 303006, 1193300, 1634279, 2097048],
  [80382, 155263, 303006, 1193300, 1634279, 2097120],
  [80382, 155263, 303006, 1193300, 1634279, 2097144],
  [80382, 155263, 303006, 1193300, 1634279, 2097148],
  [80382, 155263, 303006, 1193300, 1708016, 2093056],
  [80382, 155263, 303006, 1193300, 1720308, 2093056],
  [80382, 155263, 303006, 1193300, 1769463, 2097144],
  [80382, 155263, 303006, 1193300, 1961959, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 2035680, 2093056]]

def data_6_24 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 2035704, 2093080],
  [80382, 155263, 303006, 1193300, 2035704, 2095590],
  [80382, 155263, 303006, 1193300, 2035704, 2097030],
  [80382, 155263, 303006, 1193300, 2035704, 2097120],
  [80382, 155263, 303006, 1193300, 2093056, 2097120],
  [80382, 155263, 303006, 1193300, 2097120],
  [80382, 155263, 303006, 1193300, 2097127, 2097144],
  [80382, 155263, 303006, 1195390, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1195486, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1195510, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1195870, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1195900, 1634279, 2035704, 2093056]]

def data_6_25 : List (List Nat) := [
  [80382, 155263, 303006, 1196031, 1634279, 2035704],
  [80382, 155263, 303006, 1196031, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1204095, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1208320, 1634279, 2035704],
  [80382, 155263, 303006, 1208320, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1209684, 1634279, 2035704],
  [80382, 155263, 303006, 1209684, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1212031, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1212279, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1212287, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1212287, 1634279, 2097144],
  [80382, 155263, 303006, 1228758, 1634279, 2035704, 2093056]]

def data_6_26 : List (List Nat) := [
  [80382, 155263, 303006, 1242455, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1242455, 1634279, 2093056],
  [80382, 155263, 303006, 1248760, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1248760, 1634279, 2093056],
  [80382, 155263, 303006, 1257472, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1258836, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1260030, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1261052, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1261054, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1261054, 1634279, 2097144],
  [80382, 155263, 303006, 1277951, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1359838, 1634279, 2035704, 2093056]]

def data_6_27 : List (List Nat) := [
  [80382, 155263, 303006, 1445848, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1445848, 1634279, 2093056],
  [80382, 155263, 303006, 1458140, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1482718, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1486848, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1488212, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1490846, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1490910, 1576928, 2093056],
  [80382, 155263, 303006, 1490910, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1490910, 1634279, 2097144],
  [80382, 155263, 303006, 1507327, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1520988, 1634279, 2035704, 2093056]]

def data_6_28 : List (List Nat) := [
  [80382, 155263, 303006, 1520988, 2035704, 2093056],
  [80382, 155263, 303006, 1556478, 1634279, 2035704, 2093056],
  [80382, 155263, 450462, 1193300, 1634279, 2035704],
  [80382, 155263, 462872, 1193300, 2035704, 2097054],
  [80382, 155263, 903851, 1490910, 1634279, 2035704, 2093056],
  [80382, 155263, 903851, 1634279, 2035704, 2097054],
  [80382, 155263, 1058116, 1634279, 2035704, 2097054],
  [80382, 155263, 1181008, 1634279, 2035704, 2097054],
  [80382, 155263, 1191936, 1634279, 2035704, 2097054],
  [80382, 155263, 1193236, 1634279, 2035704, 2097054],
  [80382, 155263, 1193300, 1490910, 1576928, 2093056],
  [80382, 155263, 1193300, 1490910, 1634279, 2097144]]

def data_6_29 : List (List Nat) := [
  [80382, 155263, 1193300, 1576928, 1634279, 2097054],
  [80382, 155263, 1193300, 1576928, 1794145, 2093056],
  [80382, 155263, 1193300, 1576928, 2035704, 2097054],
  [80382, 155263, 1193300, 1576928, 2093056, 2097054],
  [80382, 155263, 1193300, 1576928, 2097054],
  [80382, 155263, 1193300, 1634182, 1634279, 2035704],
  [80382, 155263, 1193300, 1634182, 2035704],
  [80382, 155263, 1193300, 1634182, 2035704, 2093056],
  [80382, 155263, 1193300, 1634182, 2035704, 2097054],
  [80382, 155263, 1193300, 1634279, 1794145, 2097144],
  [80382, 155263, 1193300, 1634279, 1900446, 2035704],
  [80382, 155263, 1193300, 1634279, 2035608, 2093056]]

def data_6_30 : List (List Nat) := [
  [80382, 155263, 1193300, 1634279, 2035608, 2097054],
  [80382, 155263, 1193300, 1634279, 2035704, 2095518],
  [80382, 155263, 1193300, 1634279, 2035704, 2096670],
  [80382, 155263, 1193300, 1634279, 2035704, 2097030],
  [80382, 155263, 1193300, 1634279, 2035704, 2097048],
  [80382, 155263, 1193300, 1634279, 2035704, 2097054],
  [80382, 155263, 1193300, 1634279, 2035704, 2097118],
  [80382, 155263, 1193300, 1634279, 2047996, 2097054],
  [80382, 155263, 1193300, 1769463, 2035704, 2097054],
  [80382, 155263, 1212287, 1634279, 2035704, 2097054],
  [80382, 155263, 1261054, 1634279, 2035704, 2097054],
  [80382, 155263, 1490846, 1634279, 2035704, 2093056]]

def data_6_31 : List (List Nat) := [
  [80382, 155263, 1490910, 1634279, 2035704, 2094420],
  [80382, 155263, 1490910, 1634279, 2035704, 2097054],
  [80382, 302622, 1193300, 1634279, 2035704, 2093056],
  [80382, 303006, 450175, 1193300, 1634279, 2035704, 2093056],
  [80382, 303006, 482943, 1193300, 1634279, 2035704, 2093056],
  [80382, 303006, 903851, 1212287, 1634279, 2035704, 2093056],
  [80382, 303006, 1077095, 1193300, 2035704, 2093056],
  [80382, 303006, 1193300, 1212287, 1576928, 2093056],
  [80382, 303006, 1193300, 1212287, 1634279, 2097144],
  [80382, 303006, 1193300, 1576928, 1941888, 2093056],
  [80382, 303006, 1193300, 1576928, 2093056, 2096767],
  [80382, 303006, 1193300, 1633895, 2035704, 2093056]]

def data_6_32 : List (List Nat) := [
  [80382, 303006, 1193300, 1634279, 1941888, 2097144],
  [80382, 303006, 1193300, 1634279, 2035320, 2093056],
  [80382, 303006, 1193300, 1634279, 2035704, 2093440],
  [80382, 303006, 1193300, 1634279, 2035704, 2095230],
  [80382, 303006, 1193300, 1634279, 2035704, 2096670],
  [80382, 303006, 1193300, 1634279, 2035704, 2096760],
  [80382, 303006, 1212031, 1634279, 2035704, 2093056],
  [80382, 303006, 1212287, 1634279, 2035704, 2094420],
  [80382, 1193300, 1195870, 1634279, 2035704, 2093056],
  [80382, 1193300, 1634279, 1941888, 2035704, 2097054],
  [80382, 1193300, 1634279, 2035704, 2089441, 2093056],
  [80382, 1193300, 1634279, 2035704, 2093056, 2096670]]

def data_6_33 : List (List Nat) := [
  [129535, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [138366, 303006, 1193300, 1634279, 2035704, 2093056],
  [153726, 155263, 303006, 1193300, 1634279, 2035704],
  [153726, 303006, 1193300, 1634279, 2035704],
  [153726, 303006, 1193300, 1634279, 2035704, 2093056],
  [153726, 303006, 1193300, 1634279, 2035704, 2095614],
  [155263, 227838, 303006, 1193300, 1634279, 2035704],
  [155263, 301470, 1193300, 1634279, 2035704, 2093056],
  [155263, 301470, 1193300, 1634279, 2035704, 2095614],
  [155263, 303006, 375294, 1193300, 1634279, 2035704, 2093056],
  [155263, 303006, 462872, 1193300, 2035704, 2095614],
  [155263, 303006, 903851, 1261054, 1634279, 2035704, 2093056]]

def data_6_34 : List (List Nat) := [
  [155263, 303006, 903851, 1634279, 2035704, 2095614],
  [155263, 303006, 1058116, 1634279, 2035704, 2095614],
  [155263, 303006, 1181008, 1634279, 2035704, 2095614],
  [155263, 303006, 1191936, 1634279, 2035704, 2095614],
  [155263, 303006, 1192276, 1634279, 2035704, 2095614],
  [155263, 303006, 1193300, 1248760, 1634279, 2093056],
  [155263, 303006, 1193300, 1261054, 1576928, 2093056],
  [155263, 303006, 1193300, 1576928, 1634279, 2095614],
  [155263, 303006, 1193300, 1576928, 2016769, 2093056],
  [155263, 303006, 1193300, 1576928, 2035704, 2095614],
  [155263, 303006, 1193300, 1576928, 2093056, 2095614],
  [155263, 303006, 1193300, 1576928, 2095614]]

def data_6_35 : List (List Nat) := [
  [155263, 303006, 1193300, 1632742, 1634279, 2035704],
  [155263, 303006, 1193300, 1632742, 2035704],
  [155263, 303006, 1193300, 1632742, 2035704, 2093056],
  [155263, 303006, 1193300, 1632742, 2035704, 2095614],
  [155263, 303006, 1193300, 1634279, 1702398, 2035704],
  [155263, 303006, 1193300, 1634279, 2016769, 2097144],
  [155263, 303006, 1193300, 1634279, 2034168, 2093056],
  [155263, 303006, 1193300, 1634279, 2034168, 2095614],
  [155263, 303006, 1193300, 1634279, 2035704, 2095230],
  [155263, 303006, 1193300, 1634279, 2035704, 2095518],
  [155263, 303006, 1193300, 1634279, 2035704, 2095590],
  [155263, 303006, 1193300, 1634279, 2035704, 2095608]]

def data_6_36 : List (List Nat) := [
  [155263, 303006, 1193300, 1634279, 2035704, 2095614],
  [155263, 303006, 1193300, 1634279, 2035704, 2096638],
  [155263, 303006, 1193300, 1769463, 2035704, 2095614],
  [155263, 303006, 1212287, 1634279, 2035704, 2095614],
  [155263, 303006, 1260030, 1634279, 2035704, 2093056],
  [155263, 303006, 1261054, 1634279, 2035704, 2094420],
  [155263, 303006, 1261054, 1634279, 2035704, 2095614],
  [155263, 303006, 1490910, 1634279, 2035704, 2095614],
  [155263, 1193300, 1195486, 1634279, 2035704, 2093056],
  [155263, 1193300, 1634279, 1794145, 2035704, 2095614],
  [155263, 1193300, 1634279, 2016769, 2035704, 2097054],
  [155263, 1193300, 1634279, 2035704, 2090593, 2093056]]

def data_6_37 : List (List Nat) := [
  [155263, 1193300, 1634279, 2035704, 2093056, 2095518],
  [303006, 1193300, 1195390, 1634279, 2035704, 2093056],
  [303006, 1193300, 1634279, 1941888, 2035704, 2095614],
  [303006, 1193300, 1634279, 2035704, 2090881, 2093056],
  [303006, 1193300, 1634279, 2035704, 2093056, 2095230]]

def data_7_0 : List (List Nat) := [
  [4095, 80382, 155263, 303006, 1193300, 1634279, 2035704],
  [4095, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [5396, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [6270, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [6270, 80382, 303006, 1193300, 1634279, 2035704, 2093056],
  [6270, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [6270, 303006, 1193300, 1634279, 2035704, 2093056],
  [6558, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [6558, 80382, 155263, 1193300, 1634279, 2035704, 2093056],
  [6558, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [6558, 155263, 1193300, 1634279, 2035704, 2093056],
  [7710, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056]]

def data_7_1 : List (List Nat) := [
  [7710, 80382, 155263, 1193300, 1634279, 2035704, 2093056],
  [7710, 80382, 303006, 1193300, 1634279, 2035704, 2093056],
  [7710, 80382, 1193300, 1634279, 2035704, 2093056],
  [10726, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [10726, 80382, 155263, 303006, 1193300, 2035704, 2093056],
  [10726, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [12628, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [20071, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [20071, 80382, 155263, 303006, 1193300, 2035704, 2093056],
  [20071, 80382, 303006, 1193300, 1634279, 2035704, 2093056],
  [36742, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [36742, 80382, 155263, 303006, 1193300, 2035704, 2093056]]

def data_7_2 : List (List Nat) := [
  [36742, 80382, 155263, 1193300, 1634279, 2035704, 2093056],
  [61447, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [61447, 80382, 155263, 303006, 1193300, 1634279, 2093056],
  [68088, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [68088, 80382, 155263, 303006, 1193300, 1634279, 2093056],
  [68088, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [77824, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 134776, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 134776, 155263, 303006, 1193300, 1634279, 2093056],
  [80382, 134776, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 136276, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 151552, 155263, 303006, 1193300, 1634279, 2035704]]

def data_7_3 : List (List Nat) := [
  [80382, 151552, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 229375, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 266136, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 266136, 303006, 1193300, 1634279, 2093056],
  [80382, 155263, 266136, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 299008, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 376830, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 450559, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 462872, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 462872, 1193300, 2035704, 2093056],
  [80382, 155263, 303006, 903851, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 903851, 1634279, 2035704, 2093056]]

def data_7_4 : List (List Nat) := [
  [80382, 155263, 303006, 1058116, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1058116, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1181008, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1181008, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1191936, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1191936, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1212287, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1261054, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1490910, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1576928, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1576928, 1634279, 2093056],
  [80382, 155263, 303006, 1193300, 1576928, 2035704, 2093056]]

def data_7_5 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1576928, 2093056],
  [80382, 155263, 303006, 1193300, 1630208, 1634279, 2035704],
  [80382, 155263, 303006, 1193300, 1630208, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1703935, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1769463, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1769471, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1794145, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1900543, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 1941888, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2016769, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2031616, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2047996, 2093056]]

def data_7_6 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2047998, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2056191, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2072574, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093055, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2094420],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2095614],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2096767],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2097054],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2097127],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056, 2097144],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2094420]]

def data_7_7 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2095614],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2097054],
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2097144],
  [80382, 155263, 303006, 1193300, 1634279, 2047996, 2093056],
  [80382, 155263, 303006, 1193300, 1634279, 2093056, 2097144],
  [80382, 155263, 303006, 1193300, 1634279, 2097144],
  [80382, 155263, 303006, 1193300, 1769463, 2035704, 2093056],
  [80382, 155263, 303006, 1193300, 2035704, 2093056, 2097127],
  [80382, 155263, 303006, 1212287, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1261054, 1634279, 2035704, 2093056],
  [80382, 155263, 303006, 1490910, 1634279, 2035704, 2093056],
  [80382, 155263, 1193300, 1490910, 1634279, 2035704, 2093056]]

def data_7_8 : List (List Nat) := [
  [80382, 155263, 1193300, 1634279, 1794145, 2035704, 2093056],
  [80382, 155263, 1193300, 1634279, 2035704, 2093056, 2097054],
  [80382, 155263, 1193300, 1634279, 2035704, 2097054],
  [80382, 303006, 1193300, 1212287, 1634279, 2035704, 2093056],
  [80382, 303006, 1193300, 1634279, 1941888, 2035704, 2093056],
  [80382, 303006, 1193300, 1634279, 2035704, 2093056, 2096767],
  [155263, 303006, 1193300, 1261054, 1634279, 2035704, 2093056],
  [155263, 303006, 1193300, 1634279, 2016769, 2035704, 2093056],
  [155263, 303006, 1193300, 1634279, 2035704, 2093056, 2095614],
  [155263, 303006, 1193300, 1634279, 2035704, 2095614]]

def data_8_0 : List (List Nat) := [
  [80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056]]

inductive SearchTree where
  | leaf (entries : List (List Nat))
  | branch (pivot : List Nat) (left right : SearchTree)

def SearchTree.entries : SearchTree → List (List Nat)
  | .leaf xs => xs
  | .branch _ left right => left.entries ++ right.entries

def stateLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else stateLe as bs

def SearchTree.contains (key : List Nat) : SearchTree → Bool
  | .leaf xs => xs.contains key
  | .branch pivot left right =>
      if stateLe key pivot then left.contains key else right.contains key

lemma SearchTree.mem_of_contains {key : List Nat} {tree : SearchTree}
    (h : tree.contains key = true) : key ∈ tree.entries := by
  induction tree with
  | leaf xs => exact List.contains_iff_mem.1 h
  | branch pivot left right ihLeft ihRight =>
    by_cases hle : stateLe key pivot = true
    · exact List.mem_append_left _ (ihLeft (by simpa [SearchTree.contains, hle] using h))
    · exact List.mem_append_right _ (ihRight (by simpa [SearchTree.contains, hle] using h))

def searchTree : Nat → SearchTree
  | 3 => .leaf data_3_0
  | 4 => .branch [80382, 155166, 1490910, 1576928] (.branch [6270, 1193300, 1576928, 2095134] (.branch [6174, 1193300, 1576928, 2095134] (.leaf data_4_0) (.leaf data_4_1)) (.branch [7710, 1191936, 1632742, 2035704] (.leaf data_4_2) (.leaf data_4_3))) (.branch [80382, 303006, 1077092, 1193300] (.branch [80382, 155256, 1490846, 1634279] (.leaf data_4_4) (.leaf data_4_5)) (.branch [155263, 303006, 903338, 1576928] (.leaf data_4_6) (.branch [1193300, 1632262, 2035704, 2093056] (.leaf data_4_7) (.leaf data_4_8))))
  | 5 => .branch [80382, 155256, 1193300, 1634279, 1794145] (.branch [6558, 1193300, 1576928, 2093056, 2096767] (.branch [6270, 6558, 1193300, 1576928, 2093056] (.branch [4095, 6270, 303006, 1193300, 1576928] (.branch [2456, 155263, 1193300, 1576928, 2093056] (.leaf data_5_0) (.leaf data_5_1)) (.branch [6174, 1191936, 1634279, 2035704, 2093056] (.leaf data_5_2) (.leaf data_5_3))) (.branch [6270, 1193300, 1576928, 1794145, 2093056] (.branch [6270, 303006, 1193300, 1576928, 2095614] (.leaf data_5_4) (.leaf data_5_5)) (.branch [6558, 155263, 576163, 2035704, 2093056] (.leaf data_5_6) (.branch [6558, 155263, 1193300, 1632646, 2035704] (.leaf data_5_7) (.leaf data_5_8))))) (.branch [36736, 80382, 155263, 1193300, 1634272] (.branch [7710, 80382, 1193300, 1632742, 2035704] (.branch [7710, 80382, 854696, 1634279, 2093056] (.leaf data_5_9) (.leaf data_5_10)) (.branch [7966, 80382, 1193300, 1576928, 2093056] (.leaf data_5_11) (.branch [20064, 80382, 155256, 303006, 1193300] (.leaf data_5_12) (.leaf data_5_13)))) (.branch [80382, 134776, 1193300, 1634182, 2035704] (.branch [79998, 303006, 1193300, 1576928, 2093056] (.leaf data_5_14) (.leaf data_5_15)) (.branch [80382, 155232, 303006, 1193300] (.leaf data_5_16) (.branch [80382, 155256, 303006, 1181008, 1634279] (.leaf data_5_17) (.leaf data_5_18)))))) (.branch [80382, 303006, 1193300, 1576928, 2093440] (.branch [80382, 155263, 903851, 1490910, 1576928, 2093056] (.branch [80382, 155263, 303006, 1193300, 1634176] (.branch [80382, 155263, 303006, 1058116, 1634272] (.leaf data_5_19) (.leaf data_5_20)) (.branch [80382, 155263, 303006, 1193300, 2097140] (.leaf data_5_21) (.leaf data_5_22))) (.branch [80382, 155263, 1193300, 1576928, 2097118] (.branch [80382, 155263, 1193300, 1490910, 2097120] (.leaf data_5_23) (.leaf data_5_24)) (.branch [80382, 155263, 1193300, 1769430, 2035704] (.leaf data_5_25) (.branch [80382, 155263, 1490910, 2035704, 2097030] (.leaf data_5_26) (.leaf data_5_27))))) (.branch [155263, 303006, 1191936, 1576928, 2095614] (.branch [153726, 155263, 303006, 1193300, 1576928] (.branch [80382, 1193300, 1195870, 1576928, 2093056] (.leaf data_5_28) (.leaf data_5_29)) (.branch [153726, 303006, 1193300, 1769463, 2035704] (.leaf data_5_30) (.branch [155263, 303006, 464409, 1193300, 2035704] (.leaf data_5_31) (.leaf data_5_32)))) (.branch [155263, 303006, 1193300, 1768950, 2035704] (.branch [155263, 303006, 1193300, 1576928, 2095590] (.leaf data_5_33) (.leaf data_5_34)) (.branch [155263, 303006, 1490910, 1632742, 2035704] (.leaf data_5_35) (.branch [303006, 1193300, 1195390, 1576928, 2093056] (.leaf data_5_36) (.leaf data_5_37))))))
  | 6 => .branch [80382, 155263, 303006, 1077095, 2035704, 2093056] (.branch [7710, 1193300, 1634279, 2016769, 2035704, 2093056] (.branch [6270, 303006, 1193300, 1634279, 2035704, 2097054] (.branch [6174, 7710, 1193300, 1634279, 2035704, 2093056] (.branch [3680, 80382, 155263, 303006, 1193300, 2093056] (.leaf data_6_0) (.leaf data_6_1)) (.branch [6270, 266136, 1193300, 1634279, 2035704, 2093056] (.leaf data_6_2) (.leaf data_6_3))) (.branch [6558, 155263, 1193300, 1634279, 2035704, 2095518] (.branch [6558, 151552, 155263, 1193300, 1634279, 2035704] (.leaf data_6_4) (.leaf data_6_5)) (.branch [7710, 10726, 1193300, 1634279, 2035704, 2093056] (.leaf data_6_6) (.branch [7710, 80382, 1193300, 1630208, 1634279, 2035704] (.leaf data_6_7) (.leaf data_6_8))))) (.branch [80286, 155263, 1193300, 1634279, 2035704, 2097054] (.branch [20071, 80382, 303006, 1193300, 1634279, 2035704, 2093056] (.branch [18987, 80382, 303006, 1193300, 1634279, 2035704, 2093056] (.leaf data_6_9) (.leaf data_6_10)) (.branch [36742, 80382, 155263, 1193300, 1634279, 2097144] (.leaf data_6_11) (.branch [68088, 155263, 303006, 1193300, 1634279, 2031616, 2093056] (.leaf data_6_12) (.leaf data_6_13)))) (.branch [80382, 155255, 303006, 1193300, 1634279, 2035704, 2093056] (.branch [80382, 138846, 1193300, 1634279, 2035704, 2093056] (.leaf data_6_14) (.leaf data_6_15)) (.branch [80382, 155263, 301470, 1193300, 1634279, 2035704, 2093056] (.leaf data_6_16) (.branch [80382, 155263, 303006, 903851, 1193300, 1576928, 2093056] (.leaf data_6_17) (.leaf data_6_18)))))) (.branch [80382, 155263, 303006, 1520988, 1634279, 2035704, 2093056] (.branch [80382, 155263, 303006, 1193300, 1634279, 2084857, 2093056] (.branch [80382, 155263, 303006, 1193300, 1576928, 2094420] (.branch [80382, 155263, 303006, 1189204, 1634279, 2035704, 2093056] (.leaf data_6_19) (.leaf data_6_20)) (.branch [80382, 155263, 303006, 1193300, 1634272, 1634279] (.leaf data_6_21) (.leaf data_6_22))) (.branch [80382, 155263, 303006, 1195900, 1634279, 2035704, 2093056] (.branch [80382, 155263, 303006, 1193300, 2035680, 2093056] (.leaf data_6_23) (.leaf data_6_24)) (.branch [80382, 155263, 303006, 1228758, 1634279, 2035704, 2093056] (.leaf data_6_25) (.branch [80382, 155263, 303006, 1359838, 1634279, 2035704, 2093056] (.leaf data_6_26) (.leaf data_6_27))))) (.branch [80382, 1193300, 1634279, 2035704, 2093056, 2096670] (.branch [80382, 155263, 1193300, 1634279, 2035608, 2093056] (.branch [80382, 155263, 1193300, 1490910, 1634279, 2097144] (.leaf data_6_28) (.leaf data_6_29)) (.branch [80382, 155263, 1490846, 1634279, 2035704, 2093056] (.leaf data_6_30) (.branch [80382, 303006, 1193300, 1633895, 2035704, 2093056] (.leaf data_6_31) (.leaf data_6_32)))) (.branch [155263, 303006, 1193300, 1576928, 2095614] (.branch [155263, 303006, 903851, 1261054, 1634279, 2035704, 2093056] (.leaf data_6_33) (.leaf data_6_34)) (.branch [155263, 303006, 1193300, 1634279, 2035704, 2095608] (.leaf data_6_35) (.branch [155263, 1193300, 1634279, 2035704, 2090593, 2093056] (.leaf data_6_36) (.leaf data_6_37))))))
  | 7 => .branch [80382, 155263, 303006, 903851, 1634279, 2035704, 2093056] (.branch [36742, 80382, 155263, 303006, 1193300, 2035704, 2093056] (.branch [7710, 80382, 155263, 303006, 1193300, 1634279, 2035704, 2093056] (.leaf data_7_0) (.leaf data_7_1)) (.branch [80382, 151552, 155263, 303006, 1193300, 1634279, 2035704] (.leaf data_7_2) (.leaf data_7_3))) (.branch [80382, 155263, 303006, 1193300, 1634279, 2035704, 2047996, 2093056] (.branch [80382, 155263, 303006, 1193300, 1576928, 2035704, 2093056] (.leaf data_7_4) (.leaf data_7_5)) (.branch [80382, 155263, 303006, 1193300, 1634279, 2035704, 2094420] (.leaf data_7_6) (.branch [80382, 155263, 1193300, 1490910, 1634279, 2035704, 2093056] (.leaf data_7_7) (.leaf data_7_8))))
  | 8 => .leaf data_8_0
  | _ => .leaf []

def states (s : Nat) : List (List Nat) := (searchTree s).entries

def insertOrdered (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertOrdered a bs

def sortState : List Nat → List Nat
  | [] => []
  | a :: bs => insertOrdered a (sortState bs)

lemma insertOrdered_perm (a : Nat) (ws : List Nat) : (a :: ws).Perm (insertOrdered a ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    simp only [insertOrdered]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap b a bs).trans (List.Perm.cons b ih)

lemma sortState_perm (ws : List Nat) : ws.Perm (sortState ws) := by
  induction ws with
  | nil => exact List.Perm.refl _
  | cons a bs ih => exact (List.Perm.cons a ih).trans (insertOrdered_perm a _)

def listed (s : Nat) (ws : List Nat) : Bool := (searchTree s).contains (sortState ws)

lemma listed_mem {s : Nat} {ws : List Nat} (h : listed s ws = true) : sortState ws ∈ states s :=
  SearchTree.mem_of_contains h

def blocked (s : Nat) (ws : List Nat) : Bool :=
  match s with
  | 0 => ws != [goal]
  | s + 1 => !(nextD truthMask (s + 2 - ws.length) ws
      (fun ys => coversP pairs s ys && !(listed s ys)))

private lemma validPairs :
    pairs.all (fun p => truthMask.testBit p.1 && truthMask.testBit p.2 &&
                      !goal.testBit p.1 && goal.testBit p.2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_3_0 : data_3_0.all (blocked 3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_0 : data_4_0.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_1 : data_4_1.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_2 : data_4_2.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_3 : data_4_3.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_4 : data_4_4.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_5 : data_4_5.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_6 : data_4_6.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_7 : data_4_7.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_4_8 : data_4_8.all (blocked 4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_0 : data_5_0.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_1 : data_5_1.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_2 : data_5_2.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_3 : data_5_3.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_4 : data_5_4.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_5 : data_5_5.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_6 : data_5_6.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_7 : data_5_7.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_8 : data_5_8.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_9 : data_5_9.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_10 : data_5_10.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_11 : data_5_11.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_12 : data_5_12.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_13 : data_5_13.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_14 : data_5_14.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_15 : data_5_15.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_16 : data_5_16.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_17 : data_5_17.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_18 : data_5_18.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_19 : data_5_19.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_20 : data_5_20.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_21 : data_5_21.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_22 : data_5_22.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_23 : data_5_23.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_24 : data_5_24.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_25 : data_5_25.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_26 : data_5_26.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_27 : data_5_27.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_28 : data_5_28.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_29 : data_5_29.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_30 : data_5_30.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_31 : data_5_31.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_32 : data_5_32.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_33 : data_5_33.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_34 : data_5_34.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_35 : data_5_35.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_36 : data_5_36.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_5_37 : data_5_37.all (blocked 5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_0 : data_6_0.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_1 : data_6_1.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_2 : data_6_2.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_3 : data_6_3.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_4 : data_6_4.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_5 : data_6_5.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_6 : data_6_6.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_7 : data_6_7.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_8 : data_6_8.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_9 : data_6_9.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_10 : data_6_10.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_11 : data_6_11.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_12 : data_6_12.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_13 : data_6_13.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_14 : data_6_14.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_15 : data_6_15.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_16 : data_6_16.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_17 : data_6_17.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_18 : data_6_18.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_19 : data_6_19.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_20 : data_6_20.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_21 : data_6_21.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_22 : data_6_22.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_23 : data_6_23.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_24 : data_6_24.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_25 : data_6_25.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_26 : data_6_26.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_27 : data_6_27.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_28 : data_6_28.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_29 : data_6_29.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_30 : data_6_30.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_31 : data_6_31.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_32 : data_6_32.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_33 : data_6_33.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_34 : data_6_34.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_35 : data_6_35.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_36 : data_6_36.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_6_37 : data_6_37.all (blocked 6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_0 : data_7_0.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_1 : data_7_1.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_2 : data_7_2.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_3 : data_7_3.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_4 : data_7_4.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_5 : data_7_5.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_6 : data_7_6.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_7 : data_7_7.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_7_8 : data_7_8.all (blocked 7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma check_data_8_0 : data_8_0.all (blocked 8) = true := by decide +kernel

private lemma checkedStates (s : Nat) (hs : s ≤ 8) :
    (states s).all (blocked s) = true := by
  interval_cases s
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries]
  · simp [states, searchTree, SearchTree.entries, check_data_3_0]
  · simp [states, searchTree, SearchTree.entries, check_data_4_0, check_data_4_1, check_data_4_2, check_data_4_3, check_data_4_4, check_data_4_5, check_data_4_6, check_data_4_7, check_data_4_8]
  · simp [states, searchTree, SearchTree.entries, check_data_5_0, check_data_5_1, check_data_5_2, check_data_5_3, check_data_5_4, check_data_5_5, check_data_5_6, check_data_5_7, check_data_5_8, check_data_5_9, check_data_5_10, check_data_5_11, check_data_5_12, check_data_5_13, check_data_5_14, check_data_5_15, check_data_5_16, check_data_5_17, check_data_5_18, check_data_5_19, check_data_5_20, check_data_5_21, check_data_5_22, check_data_5_23, check_data_5_24, check_data_5_25, check_data_5_26, check_data_5_27, check_data_5_28, check_data_5_29, check_data_5_30, check_data_5_31, check_data_5_32, check_data_5_33, check_data_5_34, check_data_5_35, check_data_5_36, check_data_5_37]
  · simp [states, searchTree, SearchTree.entries, check_data_6_0, check_data_6_1, check_data_6_2, check_data_6_3, check_data_6_4, check_data_6_5, check_data_6_6, check_data_6_7, check_data_6_8, check_data_6_9, check_data_6_10, check_data_6_11, check_data_6_12, check_data_6_13, check_data_6_14, check_data_6_15, check_data_6_16, check_data_6_17, check_data_6_18, check_data_6_19, check_data_6_20, check_data_6_21, check_data_6_22, check_data_6_23, check_data_6_24, check_data_6_25, check_data_6_26, check_data_6_27, check_data_6_28, check_data_6_29, check_data_6_30, check_data_6_31, check_data_6_32, check_data_6_33, check_data_6_34, check_data_6_35, check_data_6_36, check_data_6_37]
  · simp [states, searchTree, SearchTree.entries, check_data_7_0, check_data_7_1, check_data_7_2, check_data_7_3, check_data_7_4, check_data_7_5, check_data_7_6, check_data_7_7, check_data_7_8]
  · simp [states, searchTree, SearchTree.entries, check_data_8_0]

private lemma impossibleState : ∀ s ≤ 8, ∀ ws ∈ states s, ¬ RunD truthMask goal s ws := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs ws hw hrun
    have hc := List.all_eq_true.1 (checkedStates s hs) ws hw
    cases s with
    | zero => simp [blocked, zero_done hrun rfl] at hc
    | succ s =>
      have good (ys : List Nat) (h : RunD truthMask goal s ys) :
          (coversP pairs s ys && !(listed s ys)) = true := by
        have hcov := coversP_ok (by decide +kernel : truthMask &&& truthMask = truthMask) pairs validPairs h
        by_cases hls : listed s ys = true
        · exact False.elim (ih s (by omega) (by omega) _ (listed_mem hls)
            (Run.perm (sortState_perm ys) h))
        · simp [hcov, hls]
      have hn := nextD_complete hrun s rfl ws (List.Perm.refl _) _ good
      simp [blocked, hn] at hc

def rootCheck (s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || listed s ws

def inputSubsets : List (List Nat) := roots.sublists

def rootCheckAt (i : Nat) : Bool :=
  (List.range 9).all (fun s => rootCheck s (inputSubsets.getD i []))

private lemma subsetCount : inputSubsets.length = 128 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_0 : ∀ i, 0 ≤ i → i < 16 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 0 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_16 : ∀ i, 16 ≤ i → i < 32 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 16 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_32 : ∀ i, 32 ≤ i → i < 48 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 32 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_48 : ∀ i, 48 ≤ i → i < 64 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 48 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_64 : ∀ i, 64 ≤ i → i < 80 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 64 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_80 : ∀ i, 80 ≤ i → i < 96 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 80 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_96 : ∀ i, 96 ≤ i → i < 112 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 96 = true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma rootBlock_112 : ∀ i, 112 ≤ i → i < 128 → rootCheckAt i = true :=
  span_ok (by decide +kernel : span rootCheckAt 16 112 = true)

private lemma checkedRoots : ∀ i, 0 ≤ i → i < 128 → rootCheckAt i = true :=
  range_split rootBlock_0 (range_split rootBlock_16 (range_split rootBlock_32 (range_split rootBlock_48 (range_split rootBlock_64 (range_split rootBlock_80 (range_split rootBlock_96 (rootBlock_112)))))))

private lemma impossibleRoot {s : Nat} {ws : List Nat} (hs : s ≤ 8)
    (hsub : ws.Sublist roots) (hrun : RunD truthMask goal s ws) : False := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (show ws ∈ inputSubsets from List.mem_sublists.2 hsub)
  have hc : rootCheck s ws = true := by
    have hv := checkedRoots i (Nat.zero_le i) (subsetCount ▸ hi)
    have hv' := List.all_eq_true.1 hv s (List.mem_range.2 (by omega))
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h] using hv'
  have hcov := coversP_ok (by decide +kernel : truthMask &&& truthMask = truthMask) pairs validPairs hrun
  have hlen := run_len hrun
  have hblocked : listed s ws = true := by
    simpa [rootCheck, hcov, Nat.not_lt.mpr hlen] using hc
  exact impossibleState s hs _ (listed_mem hblocked) (Run.perm (sortState_perm ws) hrun)

private def rowInput (r : Fin 21) : Fin 7 → Bool :=
  fun i => ([20, 30, 31, 46, 47, 54, 55, 58, 59, 60, 61, 62, 79, 83, 84, 88, 98, 101, 104, 112, 113][r.val]?.getD 0).testBit i.val

private lemma rootsAgree : ∀ r : Fin 21,
    roots.map (·.testBit r.val) = List.ofFn (rowInput r) := by decide +kernel

private lemma domainRows : ∀ r : Fin 21, truthMask.testBit r.val = true := by
  decide +kernel

private lemma targetIndex : ∀ r : Fin 21,
    (340277170583424297608986083653184389120 : Nat).testBit
      (tableIndex (rowInput r)) = target.testBit r.val := by decide +kernel

private lemma rowOutAgree (C : Circuit) (hfan : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (340277170583424297608986083653184389120 : Nat).testBit (tableIndex x)) :
    ((execN C.gates roots).getD C.output 0) &&& truthMask = target &&& truthMask := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hlt : r < 21
  · rw [domainRows ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
    have h1 := execN_bit C.gates roots r hlt (fun g hg => (hfan g hg).1)
    have h2 := congrArg (fun l => l.getD C.output false) h1
    rw [rootsAgree ⟨r, hlt⟩] at h2
    have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
        ((execN C.gates roots).getD C.output 0).testBit r := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (execN C.gates roots)[C.output]? with
      | none => simp
      | some v => rfl
    rw [hgd] at h2
    change ((execN C.gates roots).getD C.output 0).testBit r =
      C.eval (List.ofFn (rowInput ⟨r, hlt⟩)) at h2
    exact h2.trans ((hrep _).trans (targetIndex ⟨r, hlt⟩))
  · have hd : truthMask.testBit r = false := by
      apply Nat.testBit_lt_two_pow
      have h21 : truthMask < 2 ^ 21 := by decide
      exact lt_of_lt_of_le h21 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hd, Bool.and_false, Bool.and_false]

private lemma rulesOut (C : Circuit) (hfan : FanInTwo C) (hs : C.size ≤ 8)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
      (340277170583424297608986083653184389120 : Nat).testBit (tableIndex x)) : False := by
  have hsup0 : ∀ v ∈ roots, Avail truthMask roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& truthMask = target &&& truthMask := rowOutAgree C hfan hrep
  have hav_out : Avail truthMask bank out := by
    by_cases hi : C.output < (execN C.gates roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]
      exact Or.inl (Or.inl (by simp))
  have hn : ¬ IsConst truthMask target := by unfold IsConst target truthMask; decide
  obtain ⟨s, ws, hsp, hnd, hrin, hrun⟩ :=
    reach_to_run (by decide +kernel : truthMask &&& truthMask = truthMask) hn hr (avail_of_eq hout hav_out)
  have hmask : roots.map (· &&& truthMask) = roots := by decide
  rw [hmask] at hrin
  have hrnd : roots.Nodup := by decide
  let sub := roots.filter (fun x => decide (x ∈ ws))
  have hsub : sub.Sublist roots := List.filter_sublist
  have hp' : ws.Perm sub := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hrnd)).2 ?_
    intro x
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hrin x hx, hx⟩, fun h => h.2⟩
  have hz : C.gates.length ≤ 8 := hs
  exact impossibleRoot (by omega) hsub (Run.perm hp' hrun)

end PEqualNP.Outside.L_meta_114381_aux

theorem PEqualNP.Outside.L_meta_114381 :
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424297608986083653184389120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t := by
  intro t h
  by_contra hn
  obtain ⟨C, hfan, hsize, hrep⟩ := h
  exact PEqualNP.Outside.L_meta_114381_aux.rulesOut C hfan (by omega) hrep
