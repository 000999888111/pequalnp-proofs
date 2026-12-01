import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101438__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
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

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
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
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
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

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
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

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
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

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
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

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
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

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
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

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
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

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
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

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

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

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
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

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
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

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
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

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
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

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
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

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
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
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffff00cc000000ffffff00cc000000ffffff00cc000000ffffff00cc000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffcc00ffffcc00cc000000cc000000ffffcc00ffffcc00cc000000cc000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffaaaaffff0000ffff000000000000ffffaaaaffff0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffaaffaacc00cc00ff00ff0000000000ffaaffaacc00cc00ff00ff0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffafafffff0f0ffff000000000000fffffafafffff0f0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ffffcc00ffffff00cc000000ffffff00ffffcc00ffffff00cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaffff0000ffffff0000000000ffffffaaffff0000ffffff0000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffffcc00ffffff00cc000000ffffffaaffffcc00ffffff00cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffafffffcf0ffffff00cc000000fffffffafffffcf0ffffff00cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_58
def pairsG : List (Nat × Nat) := [(8, 40), (10, 26), (10, 42), (16, 48), (18, 26), (18, 50), (24, 26), (24, 56), (32, 40), (32, 48), (34, 42), (34, 50)]
def r1sG : List Nat := [8, 10, 10, 16, 18, 18, 24, 24, 32, 32, 34, 34]
def r2sG : List Nat := [40, 26, 42, 48, 26, 50, 26, 56, 40, 48, 42, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37426648723496, 37460874242096]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f80c7c36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfadafa5d7c76
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_90
def pairsG : List (Nat × Nat) := [(10, 26), (10, 74), (16, 80), (18, 26), (18, 82), (24, 26), (24, 88), (64, 80), (66, 74), (66, 82), (72, 74), (72, 88)]
def r1sG : List Nat := [10, 10, 16, 18, 18, 24, 24, 64, 66, 66, 72, 72]
def r2sG : List Nat := [26, 74, 80, 26, 82, 26, 88, 80, 74, 82, 74, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72645249473104]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1b8d032e
  | 4, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050000000000050005008080808000000000808080941400000000000014140002000200000000000200020050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 5 := S_90.noCircuit

def isoMv_113 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58

namespace S_107
def pairsG : List (Nat × Nat) := [(8, 40), (9, 41), (10, 42), (10, 74), (11, 43), (11, 75), (32, 40), (33, 41), (33, 97), (34, 42), (35, 43), (35, 99), (65, 97), (66, 74), (67, 75), (67, 99), (72, 74), (72, 104), (73, 75), (73, 105), (96, 97), (96, 104), (98, 99), (98, 106)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 32, 33, 33, 34, 35, 35, 65, 66, 67, 67, 72, 72, 73, 73, 96, 96, 98, 98]
def r2sG : List Nat := [40, 41, 42, 74, 43, 75, 40, 41, 97, 42, 43, 99, 97, 74, 75, 99, 74, 104, 75, 105, 97, 104, 99, 106]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [38531282061864, 73715117271114, 73817792325729]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000f0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003fc0ee3c0cddb2fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9fd7af66ffc5ee3c5cddb2fff928
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300030003000300030, 64, 68)] (by decide +kernel) (by decide +kernel) low_113

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 40), (10, 26), (10, 42), (10, 74), (16, 48), (16, 80), (18, 26), (18, 50), (18, 82), (24, 26), (24, 56), (24, 88), (32, 40), (32, 48), (34, 42), (34, 50), (64, 80), (66, 74), (66, 82), (72, 74), (72, 88), (72, 104), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [8, 10, 10, 10, 16, 16, 18, 18, 18, 24, 24, 24, 32, 32, 34, 34, 64, 66, 66, 72, 72, 72, 96, 96, 98, 98]
def r2sG : List Nat := [40, 26, 42, 74, 48, 80, 26, 50, 82, 26, 56, 88, 40, 48, 42, 50, 80, 74, 82, 74, 88, 104, 104, 112, 106, 114]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [79242319239760, 105656500754984, 20213329307696, 19835806296090]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf849aa5689219d183175902124ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0b4001400140014001400140014001400808080808080808080808080808080d050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | 0, 1 => 0x4000400040004000400040004000400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436805462705436505432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc03c380e0f3e4f8c7c0f0000003fc306c1cef1fc7c3ff0000
  | 0, 1 => 0xe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a940357a5e4f3c4f0c7e0f495a56bfcb0ec3cea1686c3ff0928
  | 0, 1 => 0x10a424e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa7ce9e4495745bd494313c4053eefe431eb6197f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_121 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 40), (9, 41), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 48), (16, 80), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (24, 26), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (34, 42), (34, 50), (35, 43), (35, 51), (35, 99), (64, 80), (65, 81), (65, 97), (66, 74), (66, 82), (67, 75), (67, 83), (67, 99), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [8, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [40, 41, 26, 42, 74, 27, 43, 75, 48, 80, 49, 81, 26, 50, 82, 27, 51, 83, 26, 56, 88, 27, 57, 89, 40, 48, 41, 49, 97, 42, 50, 43, 51, 99, 80, 81, 97, 74, 82, 75, 83, 99, 74, 88, 104, 75, 89, 105, 97, 104, 112, 99, 106, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [80371912415824, 38530472095784, 107834337472592, 79586873008424, 27536264941594, 80312014622794, 38564697680177, 107834874351664, 73817792325729, 107799977732170, 105656517532200, 20939614597146, 36391445207600, 73817926938721, 107860743694384, 80415803132456, 79242336082768, 20938555926554, 80312014622760, 107902652783201, 107902884532321, 108040088594529, 38530473663016, 107800514611752, 38590601637928, 105656517597992, 73714844192842, 108040323475553, 108040222814305, 73749072845392, 73956690905680]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 16
  | 5 => 206
  | 6 => 856
  | 7 => 517
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd0fa06bc5770dfbbff705ceaca74fc8a2a95a3aa00d38cd96993a409378c4868206955c7db313e95352497736ff904b26c5b56a24a78c4c204fb775013f5a98
  | 5, 0 => 0x4c1ed9404c0e1d53487c705948697f7d44e30eab43a98b2442d75b12415119934025d9553ff6b2d33f7d17b83f1602ca3d78c7723ba331603a8468353a6106cf391e82cd3763fbe23730c80235f0d40435cb617b34892b6f337afc0f333faab732f0a1833283a4d33027ea142faa84402e1700332ca99d952a0dfeea2941df5428e6228e277cf2f32678838825acb8dd242642e12159620620a3efae205691341ead05d31e6f9f5f1e6122ea1d752a6e1c7ab8251be4bf601b17df5c1a7c6ff219dfd46018bf9b47187e94b417137a2716b225191499b94e1210b1431159a49610c3d70b104353370a9bedeb09aa0bcd06aba4ae0480aca50391541701db0cc8
  | 5, 1 => 0x95f99aea95d7d2de952b00379527d0b0941df387936c92f992c7b9ac92125a57913ca1ff8c9201a08b5ca6598afc6e288ab9975988dde93387cca73987257aae862ad40c8508a38b848114eb843a127e838ab97081e02e7b81621c6080800a697fe286cf7fafca597f06c3627ea4cc787de723457d56b22d7d477a8d7d1438237b8576607b5001a379d7c0cd79a34b0b75e0fb657509046674d5968f730e5dd271e98cea6d59b2e26c9913836afe5c7b67ebc187672d5a81666463ce65b21b7d63379ae3627630706259f37460c53fc0609977b1600a70325e573b655d9b8f085d56e8065a50784859beb42e548957b7546f327e5052ace54ddd91204ca9968f
  | 5, 2 => 0xf38a2399f28b496ef16dc723efc8c3c9ee8304b4ee7e9ccced9a6a81ecb2a254e98c5836e7f4e917e73c4fe9e39c5beee1410587dd23bcc9dc9ea912dbf65571d855b52dd8520b04d7433a24d558c189d325f166d15543c7d12a9592d0d44837cc740530cb5af626cb4a37e3ca2b6c9cc683bb0ac571b2ddc17e8474c15917a1c0a409a6bbc35a05bba9a461bb1da5c5b62ba331b5c65250b4e6ab61b218b2d3b1abd8feb17637c5ae4e4ff2ac297333a9d81323a9bda51ba6b24883a6ab0a42a5fcbdc1a5b18cc3a58c8f05a53fe307a4237aa4a3cf647ca1e6bd72a1af3640a17480c49f28cb9a9d1dc2b89b7870089b51d935976d8fe49740171c96a2ddc3
  | 5, 3 => 0xff98c01fff20923ffe6c6a27fde29a91fd175f89fcf39443faaaa2f7f8b7b987f79835e4f72a4273f63152c7f5951136f522c6dcf483e318
  | 6, 0 => 0x139c88b112e80db912e2571212dd64cd12d3ad48127f020511aa29341046b6ef100debb90fd9cb910fd24a1c0f68f8c60f5125700f394ae60eccbee10e9d4dbb0e74a1110e7341350e6333df0d692db60d5cd22e0d4bedc00ce084b20cc125b10c2956470c24f9420bce07c80bb4301d0baed0a30b433bd30ab0f3280aa227f00a95eded0a88425d0a2421a0093e5b76092fc9eb0845db1607ed151907ca7a0407b16d31075b4ebc072c75ba070bf60106f8e4bc06f8d78105d47eb9059fb07d055316dd043b845604235c7803de67b402f1b0e902a7ba0a025cff6f012477cb011f569c01071bb500f7c605006ae5270057a733004cd863003e9048000d4e6f
  | 6, 1 => 0x26022cde24dbabf02490edfe246c7075235fa4152254be88224190ab2178481e216113dd20ebb29220c48530205f407b1fc3bc8b1fa0b80a1f9955801f6dcff91f1ae7411ee6e86c1ee32b8f1ed4fe901ecd74b51ea1d04a1e98c7271e07a5031e077b601df3c8f01da02f631d74250c1d1249fc1d0db0121ce2b56d1cba07651c9152101c8e27361c711ad91be8ef0f1a8a0a2f1a7da17919d796f41974ad8a194ef0d3193c889218e0fd6218caca9418c73f6d187308c018710c9818379b5717c07dff173b8f2c172fd9a81645767e1627f16315e7169a15b1fb80153bb60a151f7c2f151d1bde14fd8a9d14ccc829149ff3531493b95013f8ae2e13a00045
  | 6, 2 => 0x38e9957138c7d61c38a024ba382bd9a03814303437de540a37b484ff37abcd0537a6834137565e5036c2410836beeb7b36586fbb3650743d36483bda364177d636375d523618364a360dd1b835a0112f355d00bb34a180c9348c1be4340d5b06339526b3337afc0f33105f8532e787b232bec7703239c0e831d37953311ac2d030df219e2fbe626e2f993c9d2f33925f2f1d08cf2eb155be2e8eb9612dbcfe092d60db1e2ca5bc8e2c5aa4582c52a8da2c243f3a2c1006552c0f1f1f2bce34102bc7c3ba2bb164d92bac9e552b60c6bc2b606f2e2a8e50812a3f58b629bff37e297881852920052728e6228e278e7ca127091b2426f4839026e2b03f2656d23f
  | 6, 3 => 0x4ac27f8d4a9cdd7d4a67fab74a3d51cb49d77cfc498f11d54933ade2490f600649049c0448ec8b9f4883338c482d771c47eb4dff479158a947451b31474145b946fd036946f709a445fa763245f95a4c45f3f92045dcfdd045c1c39145bcc4b04566fb554451075244346c99435caf9d41d958e341a16bb6415084304145aaba413286644111c6c540c2896840c22769409b2a934063c0c240541d92403f433940265a4e40262c4e3f7309863f55c9903f2be55d3f1a47cb3ecb7f493e87c87a3e0b26693e083f9e3de099023d7a6ac13d78c7723cf6e0d93c8670dd3c6829e83c21d4ad3bdd95ba3b5cd85a39bc2dd1396caf1a393a9667392392e23908f6b3
  | 6, 4 => 0x60423d8f603460735fe3878b5fb3e3c25fb0f24b5f2f82615f172d285f166b765f16187d5eeafb6e5e4b27485dd7ee5b5d7042ba5d218ec55ca572a65c4f3c3c5c3b23245ad3a81f5a830f1b5a531aa959d8e69f598ec0e6592d4dfc58e902af5883a1e65878ed5d57d28823579063e256a6d7e5563d06985635e6ee55e9a8d155abfea35584a80c5531b6fe552bff9e5526f8ad551f0a4154f665a654dd4ebb54837ddb5432a0f8531fecb0526fa86c5161627551601010512fd37f51134b0d50facecc501457624fffa6824f69ee704f3bc6124f1b67b64e4d9c5b4dd4bcc04d1b0fde4cf765614cceb88d4c3f3b354c040f214b33ccac4b0f92284af89a43
  | 6, 5 => 0x73b5afa7733d9b0d731afff87314ba3d730249b572fe6aa572e56d3b72dc058472da388c72d5f55372c9e94f727cfbae72640fba725d41717257e3fe723ba702720967d471d90dcd719fe30870e01e2170a741ba706bf3786f7917c86eacdf6d6e422b636e2912a66e0e5c4d6db9539d6d8a1df06d83ce3d6d74d1d66d3e77436d1caf376cd9f1866c89aa906c4b46d46c484bf96c4362616be8a5fe6afe5c7b6a1990aa69b90f1469b1af2569a78f84699bce40697c92ec68f956e3683ddb9f677372b466e113bd6699c99a65b40803659d8a3b657203e76560461363ad51e2638602da62dff855628bdf2d624c538961b66d536135f00361171d4160bb318e
  | 6, 6 => 0x877d525b8771392e873975038690303a85932c4b854ab94584b74a1d842ceb5f841c089f8410ae6383f4a95682be8309825226c1822bf44381d0377d81a9d6f781558cd880b5e90c80a21c04807afd2a806707e2802e2aa97fdbe16c7fadc44f7f89baee7f60d11c7f5249f77e4a89287e2fbe257e222c9b7e0f37d07defe69b7dbd1e917d477a8d7d0625a27cd488127c0cda0e7c0733377bee1c4c7be04a927ab97eba7a928b787a631b177a38aaab79d9302c79bd7d7c786838c3783ff6c677b71f0077971ac27791f31a77729d39772e0a787665d0d975955ff375586ec3754cedbd74eca3b074b9908b746814b87464170e74116c6d73ee0db173d0cdbb
  | 6, 7 => 0x99cbdd2b995bd12d98810c9e983b546b982a874497f8400297f6428297f546d1971bbd3f968c517e9662dc61963a03e9956afda8956125f395488df0953635b994d7943294c8f3a594a3b668948e9fba94242d8c9417f389939c7a67935a4a569319fb7092ec9d6392a7d36e928fe22991ca77b491bda4aa90c94cf590c4b4fe90adef5d907fbfef8feaef0b8f5684558f4884a88f106dd18eb26ec48e3bb8488dec331d8d7d137d8d76c3498d0d485d8cbe99fd8c68e7718c6510fe8c29bfa68b6017398b4ac28d8b14f6ab8acc4c728a9fe7678a5c8b148a1dfaa98a14fe2789ef66bc89b902b589ab8fb288ea930188dde93388c295af8848548b881b1ebd
  | 6, 8 => 0xacf2021fac9630aeac8ae4e6ac21417faba33035aaf8af18aa1c053daa1b47c1a9c9b9e5a9a97fe1a95a0b4ea93cc1d4a8dc359da855a75ea84766cda82e5c49a7c98f4aa74d2539a7151a37a6ecaefda6b9e384a5f0cd6da5dfdda7a5db0c78a5c58bcfa5684161a5579d9da52f5022a50cb3c5a489459da43af86da3ffa715a3f0aaaea3e9738da394ede8a2a47515a28d1983a27ed801a22bbe4da1f40de5a1b01d60a1a84311a19941bea11d8c09a0dae984a06e0bd29f5ef1569ed0914d9e9f217a9e5710429e2f26439dcd239a9db487779d36c1d39d0d17d79c93a0139c1292919bf0041b9b8097139af112149aae1c849aabe7369a01dbb299e6c2e4
  | 6, 9 => 0xbe52ed5bbe31ab9dbd8f60a2bd2d850cbcfd01abbc47034abc1cbc2cbbc7e698bbb483f9bb60455fbb440863bb34fb1dbac3c0b7b999ef4cb967db34b940680ab91bea81b9070c0eb8f32b0cb84c1055b82792ccb80f1e21b80ea9e1b780d30bb72f5eecb6e2e0bab6e1bb26b693fc11b685a3f7b66751e6b6555c62b6253787b5fdb4a3b5dca9f4b5d4ae76b594da7bb5920bf1b51f00c1b4fe37c9b47918c9b4733697b4698782b45e9366b45521f8b419d0a0b3c91546b36bf98fb33a8d37b301a05cb274008fb2453230b244765ab1fcc299b1d9179cb09efd09b035da7caf2d1b85af1e1f1eaee21f38ae8760c5ae38c3d0ae29c769adee7611ad59476d
  | 6, 10 => 0xd07f0905cf1dfdd8cef6e7c1cec96222cea3a4afce5b8b66ce0e5e46ce0a5d32cdd30ceecdbfab7eccdeb539cc67a335cc05d85ccbf5293ccbcd92cccb74600acb5b491fcb01783fcae75ab4caca898cc9fc9a2dc8c73da1c8690372c85d92cec84cb5e3c7361e66c6fd55dfc67383a6c643c7d1c6212cbcc5dc94f7c5afef0bc5832872c4cb96bfc4620e40c40ecb2ec3d5418bc3a51887c3991644c37984c5c2e0e9d6c210552ac207908bc18d8c8cc16848c6c10a1e64c0df8689c0d52e00c0c66f9ec08603abc064bfecc00dcb31bfec839fbfc37d72bf91da05bf4e78bdbf39c570bf061462bedf0657bed00bd3beb9a518beb0da3bbe85c39fbe58567e
  | 6, 11 => 0xe40dcf3ce3bbd5e7e3b8beb7e39cd654e36a437fe307a4f4e28436cce136f755e1162a03e1132f28e0e2e707e0c1cc36e0b01030e09e6983e05f4d52dfb89aacdf7670e2df42654adeed80a0decd130fdebf1636de46aeabde3ced5bdd605f50dd474865dd24fbcadd24276ddd08becedb390b44dab825c0da3fa1c7d907fcd3d8f4b324d8a17012d84a5a62d80c29a9d7afca9ad756c25cd7392bf2d7275b07d6dd9c78d6afb8bed6656e98d66181efd5f33131d5c140d1d5957c9ed5591482d503979ed4ff43a2d4a3a60cd448fc72d3a1a507d36293edd32cf2b4d30f78ebd3040ff8d22ecfa9d2290d37d224e7d8d2121ea4d1ec956bd14a3c48d0abd30d
  | 6, 12 => 0xfa08c5f3f82ef13ff812e089f7dea68df7d7b04bf7c430fff78fd696f73b5939f7184cb9f6f6d772f6d274adf6a94b46f6979228f659dbd0f617f24af5ca5195f4e3da7ff4dcac55f4abb692f38c241bf351bb1af30bfeb6f21b762ef1dc1e37f1bfe13bf1023808f0e34746f0011633efddca39ef8c3a5aef8461e9ef165a0bef0bced3ef0294b5ee151526edb68a1aed9aa1b7ed080876ec0898f9ebc5024feafc6f46eae6ba38eae60f1ce9b6660fe98075f7e9804419e953efb7e935e95ee8dc4f9ce8dbf998e856ab96e83a75f9e8087e3ce7e5e327e7bbc6b3e747dedde700eae5e6d44b03e6817028e667ba60e64e6dc5e6356e1ce50e0370e4a02e33
  | 6, 13 => 0xff9c5d72ff409013fee8ddd8feda77b8fec160cdfe9714fffdad1060fd9b0387fd42d72dfd231ebafd223201fd0e2a9efd0992a7fced55abfcbfa0a9fc640b3bfc045832fbef6fc9fba6e3defb4d9391fb3feefdfb3fa538fae112a9fa72a3ba
  | 7, 0 => 0x1d500fcb1d01a1091b1cd72c1ac3ec721ac18ce019a3f21b197aebee195ac5ff1905db9c18aca1a818a376aa18892f9c16283dbf15e7169a159fdd6e157f5514155ce7de14c3bc34145d3e5b13f04d2b1368e6a612d358fd12cd6c321205ab7f112e083010877f100fe501130edc6b6e0e816fe80e74a1110e642ff20e3f29530de813b90d8d18330d6fd83d0cdcbfac0cc883210bb10e720b6e18e20b5cbab70b3730e60a154df508d58d9a07cc8ec406f8bd6406d6c49806b4283b05c48a2b04f9368d04c3c98104077b5a03691b930353fb780336bb820279124f0247e62b01fd4dba017475f4016debbb012ff42d00d6ba390060a4f10006692b00036e50
  | 7, 1 => 0x3c9f92da3c999f173c3ba5483c1198123c0289243b2b68793b016e093acd987f39ef1cf938ea727938de045d38c7d61c3808f66537f61ac437abcd0537390c443733800436f5cea436483bda3584744b355343a035417ebb3500f0fa34f079c034ce2f2833ea81f3316df3dd314494fb2fd3f9992fbdc9b62eca0ab92e8e2d512e6a0a942dbcfe092d2e1dd62cc06d712c3c2ef52bb164d92b4151942a6c17792a64c9092a56ffdb2a4cf9df2a4789132a140a4b29c7015929566118291c484a28af9270279b113026ca6ecb24a8605e23b408a9229b70a42221a016203167f82020335520170cbb2013dd241ff75add1f5d98951f5895b51f05e4e41dd91d00
  | 7, 2 => 0x625ec706624e323561c9809d61b9d10a6106e5dd602f6f5a6022c58c5fe2ec705f2f82615f166b765ebc9a965eb59f145e5e55825bdefcb95b4dbb2059cb9d2759206ba1589270d95886b91657b68b4f579063e2574e292056ce9747569c0c2d55d9716d55b280305548aee35531b6fe546f868652bead63529a7f285167cd6c515430d0513237be50d3c3be50ae45ee50a43cf64fbc899c4eabdec14b4ae3804a9cdd7d4819b5bd4810444f47346c5b4724aab546ecf04046a6719345899ee445855553441ecddf435caf9d42d941754293be184280078141e4e9c041224f00408bb97f405153053ffba3983f074be33efebc5d3ed2bc743dd727943cf7e42b
  | 7, 3 => 0x83cfc13f83b2814983467d858333e97281d0377d81a7a2db80f088197ea131737e4a996a7e42ec5f7e1df2267e007b527dcc87917d3b66707d0f120e7c2515ef7bce21f67a9a84097a0c894179d1f5dc79b4b5e678c925c778b1a40477bf137f77b8d3df7773e10e7757f8ab76c2c74b75a051537574029c7510569874ba5f89741bfee3738918a57373bd037316caff72ca05fc725ec27972274a8c71f1158671814007710f6b2e6f3d1c5b6f1fdc656f0a91e26e28f4d16e1f086e6cc4fbe86ba0a4886af44e496a4add8f6a1ca446686708a867d51b3e6792710b671db64464c227476430efb863f7cd6663941b5063073f1f62ce2b1d62b20a1862794457
  | 7, 4 => 0xa1e4e598a18c39b8a0b7500ba09204afa08fa2eb9fdd052d9fb105449f6f52749f1950499edcd3239e5d4a479e5110449d9705819ba6ea999ad1f27f9ab407139aa8ec559a3a991f9a09efa999f6b1b599dd9aca99ac9e57998fa110984efabd980b843197ea1b9d9691d7889662dc61965ec54895fd2b2e95a4c8a0958788aa942378e4935b83fa92fbb26a9257933691b101dd9165d6e490c94cf59060c6da8ff8e6528f89111b8f28ea918e2dc6118dfa1d508d0ffddc8c6510fe8bfcfe078bbdf5228ba0b52c8a34a9e88a14fe2789fbc7958897ceac881bbd8988071dbe87f63b4c87db1dd58662fb778638627485640cd1852166c1849e699d846a0a0a
  | 7, 5 => 0xbd3828d2bca7cd03bc9766d1bc64d773bbff4f8abb7154c2bae1b2adbad819c4b9ebde58b9c91325b96860c7b8e5c5a5b8be47cbb84c1055b827c360b82792ccb7ce58d8b71ac66cb6970836b58b8b04b549f4efb44a8350b4080fc1b3997487b381e50cb313b80cb2c0f985b277a1dab264aa4cb210808eb18285c6b04cd92cb0398f7db0142933b0050adaae84dfb4ae38c3d0ae29c769add08d75ad4c55b8ad3b9333ad380d8aad1acd94ad061b83ab4c298caad2c5a2a9cbd429a99fd440a8da9b51a8d83e35a87dd6cea8657c0ea816d6f7a63bc41aa5bc7f85a4ffe906a43af86da394ede8a33bb3f4a33532b4a30c47c7a2577732a235ce3ba22e638c
  | 7, 6 => 0xd9a1dbc8d94fd760d9183f98d8695424d80c29a9d717d1f4d6553734d5b6f79fd5a42fe4d4cce91cd43b11edd40f3fe9d1b83b88d17f2342d134b582d12a0bb5d1241eead1202538d0bea8d4d0b671f7d028772fcfeb68e2ce0e5e46cd28a3efcd1a0691ccdeb539ccd822a0ccbae2aacc576bd1cba66481c9fc9a2dc9f7ef36c9b06b06c9a4c1e7c9846b1dc9182312c8bc1351c7c87d5dc7361e66c72c4052c71efc50c52d7750c4df7e10c4dc2d7bc48117bec37984c5c35efe00c2e660fbc2e0e9d6c2852d10c224c6c1c20e96dec1c29250c11bfd75c1118b00c065a33cc015c6afc00dcb31bfcb28acbe82f696be4972d8be45c73ebde62b99bdc54d63
  | 7, 7 => 0xfbf8fdf6fba95028fad4fa85fa925800fa294a6cf99db6f8f95820c1f7e95c25f7c73f88f7aafa6df7412531f73a998af73944c0f6470184f4b6c0eaf3ef82caf3db2703f3983173f36f0619f2e8d555f2628dfcf1e4de4ef0b853bceecf3f15ee9cd90bee7f9915ed69d689eaff1a92e9f1b767e998044ce9937253e8fa0659e8ecd955e82a3e95e6f22dbbe60c9330e593c427e4ae0a0fe490ca19e369d59be2ff1316e249907ae237fda9e1ee937ae18fdf17e15538c5e10fcd1fe010963ddffa5d8cdefe98d2dedcc2c7deb3bc9adeb2413ade82192dddd3771bdd4895a6dcced7c4dc971a35dc60f330dbe3e667db55eb9fdaef8eb2dab825c0da6193ea
  | 7, 8 => 0xfecbb51cfe525650fe40b419fcb65cd8fc153af2
  | 8, 0 => 0xe8ecd955e388f41bdf0605d7daef8eb2da6193ead717d1f4cd1a0691c8bc1351c8901368c2852d10b313b80ca097e2039c90aff190717f2f7dacd9be7d4e94aa61c9809d60d528e860128e285f6186d85ae762a9569c0c2d4e9cd50441e4e9c0418bafcc3f074be33a0d165439f6e67137f61ac434901c96344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0a0e0a0c000c000e0a0e0a0c000c00f0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f000f0f0c000f000f000c000c00f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f000c000c000f0f0f000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f000f0f00000f0f0f000f0f00000000000000000000f0f0f0f0f0f0f0fa0a0a0a000000000f0f0f0f00000000f0f0f0a0f0f0e0a0000000000000000f000f000c000c000f000f000c000c00f0f0f0a0f0f0f0a0000000000000000f0f0f00000000000f0f0f0000000000f0f00000f0f00000f0f00000f0f0000
  | 0, 2 => 0xf0f0f0a000000000f0f0f0000000000000000f00000f0f0000000f00000f0f0000000030f030f00000000030f030ff0f0a0a0f0f00000f0f0a0a0f0f0000c000c000c000c000c000c000c000c00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0c000c000f0f0f0f0c000c00f0f0f0a0f0f0a0a0f0f0f0a0f0f0a0a
  | 0, 3 => 0xf0a0f0a0f0a0f0a0f0a0f000f0a0f00f000f000f000f000f000f000f000f00d050d050c000c000d050d050c000c00c000f000c000c000c000f000c000c000000f0f00000f0f00000f0f00000f0ff0f0f0a000000000f0f0f0a00000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0a0f0a0f0a0f0a0f000f000f000f00
  | 0, 4 => 0xc0c0c0c0c0c0c0c0000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000f00000000f0f0f0f000000000f0f0f0fa0a0a0a0f0f0f0f0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0a0f0a0f080f080f0a0f0a0f080f08f0a0f0a0c080c080c080c080c080c08
  | 0, 5 => 0xf000f030f030f000f000f030f030fa0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0000000f0f0f0f0f000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f000f0f0f000f0f0f000f0f0f00e0a0e0a0c000c000c000c000c000c00a0a0a0a0b0b0b0b0a0a0a0a0b0b0b0bf0f0a0a0f0f0a0a0c0c08080c0c0808
  | 0, 6 => 0xf0a0f0a0c080c080f0a0f0a0c080c083030303030303030303030303030303f0f0a0a0e0e0a0a0f0f0a0a0e0e0a0af0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a5050505000000000f0f0f0f0f0f0f0ff000f00000000000f000f0000000000a0a0a0a0a0a0a0a08080808080808085050505050505050505050505050505
  | 0, 7 => 0xf000f000f000c000f000f000c000c00f0f0c000f0f0c000f0f0c000f0f0c00f0f0f0f00000000000000000f0f0f0ff0f0f0f0f0f0f0f0f000f000c000c00c0c0c080c0c0c080c0c0c080c0c0c08f0f0a0a0f0f0a0a00000000000000001050105030f030f01050105030f030fe0e0e0a0c0c0c000e0e0e0a0c0c0c00
  | 0, 8 => 0xf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000f0a0f0a0c000c000f0a0f0a0c000c00f0f0e0a0c000c000f0f0e0a0c000c00c0c0c0c0c0c0c0c0c0c08080c0c0808f0f0f0f0f0f0c0c0000000000000000f0f0f0a0f0f0e0a0f0f0f0a0f0f0e0af0f0f0f0f0f00000f0f0f0f00000000
  | 0, 9 => 0xf0f000000000f0f0f0f000000000f0f0000a0a00000a0a00000a0a00000a0af0f0a0a0f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a0a000a000a000a00a0a0a0a0a080a080a0a0a0a0a080a08f0f0f0f0f0f00000f0f00000f0f0000b0a0b0a030003000b0a0b0a03000300f0f0a0a0f0f0a0a0f0f00000f0f0000
  | 0, 10 => 0xf0f0f0a0f0f0f0a0f0f00000f0f00000050005000500050005000500050005a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0a0a00000a0a0000f000f00000f000f0f000f00000f000f5050505050505050000000000000000f0f0f0f0c080c080f0f0f0f0c080c08f0a0f0a000000000f0a0f0a00000000
  | 0, 11 => 0xa0a0a0a030303030a0a0a0a03030303f0a0f0a0f000f000f000f000f000f00e0a0e0a0c080c080e0a0e0a0c080c08f0f00000f0f00000f0f00000c0c0000f0f00000f0f000000000f0f00000f0fc0c08080c0c08080c0c08080c0c0808f0f0e0e0f0f0e0e0000000000000000c0c0c000c0c0c000c0c0c000c0c0c00
  | 0, 12 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0ac080c080c080c080c080c080c080c08a0a0a0a0a0a0a0a0a000a0008000800f0f0a0a0c0c08080f0f0a0a0c0c0808c0c03030c0c03030c0c03030c0c0303f0a0f0a0e0a0e0a0f000f000c000c00f0a0f0a0f0a0f0a0000000000000000f0a0f0a0c080c080f000f000c000c00
  | 0, 13 => 0xf0000000f0000000f0000000f000000a0a0a0a000000000a0a0a0a00000000c050c050c050c050c050c050c050c05a0a0a0a0a0a08080a0a0a0a0a0a0808f0f0f0f0f0f0f0f0f000f000f000f00f000f000f000f00000f000f000f000ff0f0f000f0f0c000f0f0f000f0f0c00f0f0c000f0f0c000c000c000c000c00
  | 0, 14 => 0xf0a0f0a0e0a0e0a0000000000000000f0f0a0a0f0f08080f0f0a0a0f0f0808f0f0f0f0f0f0f0f0c000c000c000c00f0f0f0a0f0f0f0a0f000f000f000f00f0f0e0a0f0f0e0a0000000000000000c0c0c0c0c0c0c0c0c0c00000c0c0000f0f0f0f0c0c0c0c00000000000000000050005030703070005000503070307
  | 0, 15 => 0xf0f0f0f0c000c000c000c000c000c00f0f0f0f0c000c000f0f00000c000000f0a0f0a0f0a0f0a0f080f080f080f08c0c0c0c0c000c000c0c0c0c0c000c00f0f0f0f0c0c0c0c0f0f00000c0c000030f030f030f030f030f030f030f030ff0f00000c0c00000f0f00000c0c0000a0a0a0a080808080a0a0a0a08080808
  | 1, 0 => 0xf0f0c000c000c000f0f0c000c000c00005000500050005000f000f000f000fc0c0c0c0c0c0c0c03030303030303035050505040404040505050504040404f0f0f0a0c0c0c080f0f0f0a0c0c0c08f0a0f0a0f000f000f0a0f0a0f000f00a0a0a0a0a0a0a0a0a0a0a0a08080808f0f0e0a0f0f0e0a0f0f00000f0f0000
  | 1, 1 => 0xf0f0f0a0f0f0f0a0f0f0f000f0f0f00f0f0f000c0c0c000f000f000c000c00f0a0a0a0f0000000f0a0a0a0f000000f00000f0f00000f0f00000f0f00000f00005050000050500000505000005050050005010501050005000501050105e0a0e0a000000000e0a0e0a00000000c0c0c0c030303030c0c0c0c03030303
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f000f0000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0fc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0000000000000f0f000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0ca0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b
  | 1, 3 => 0xf0000000f0000000f0000000fa0a0a0a0a0a0a0a0a0a0f0f0a0a0f0ff0f0f0f0c0c0c0c0f0f0f0f0c000c00f0f0f0a0f0f0f000f0f0f0a0f0f0f00c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0aa0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f
  | 1, 4 => 0xf0f0f0a0f000f000f0f0f0a0f000f00c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c3000300030003000300030003000300f0f0f000f0f0f000f000f000f000f003030303030303030303000003030000f0f05050f0f05050f0f00000f0f0000f0f0f0f000000000f0f00000000000000000000c000c00000000000c000c00
  | 1, 5 => 0xf000f00000000000f000ff0a0f0a0f0a0f0a0c080c080c080c08f000f000f000f000000000000000000000000000000f0f0000000000000f0ff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0f0f0f030303030f0f0f0f03030303f0a0f0a0f0a0f0a0f0a0f0a00000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e
  | 1, 6 => 0xf0a00000f0a00000f0a00000f0af0a0a0a0f0a0a0a0f0a0a0a0f0a0a0af0f0f000c0c0c000f0f0f000c0c0c00a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0af0f0f0a0f0f0f0a0f0a0f0a0f0a0f0af0f0f0f00000000000000000000000000a000a00000000000a000a000000000000000030303030000000003030303
  | 1, 7 => 0xf0f0f0f0c000c000000000000000000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0ac0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d00000000000000000000f0f0f0f0f0ff0a00000f0a00000f0a00000f0a0000c0c0c0c0c0c0c0c0c000c000c000c00f0f0f0f0f0f0c0c0f0f0f0f0c0c0c0cc0c0c0c000000000c0c0c0c00000000
  | 1, 8 => 0xa0a0a0a0e0e0e0e0a0a0a0a0e0e0e0ef0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cc0c00000c0c00000c0c00000c0c00003030303030003000303030303000300f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0ca0a0a0a0f0f0a0a0a0a0a0a0f0f0a0af0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a00005050000050500000f0f00000f0f
  | 1, 9 => 0xa0a0a0a0a000a000a0a0a0a0a000a00a0a0a0a0a0a0a0a0f0f0a0a0f0f0a0af0f0a0a000000000f0f0a0a00000000a0a0a0a0a0a0a0a0a0a0a0a000000005050505000000000505050500000000a0a0a0a000000000000000000000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0ac0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f
  | 1, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f0050505050505000005050505050500000000000030303030303030303030303a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a00000000000000000000f0f00000f0f0050505000505050005050500050505f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0ca0f0a0a0a0f0a0a0a0f0a0a0a0f0a0af0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c00a000a000a000a000a000a000a000af0f0f0a0f0a0f0a0f0f0f0a0f0a0f0ac0f0c0f0c0f0c0f0c0c0c0c0c0c0c0cf0f0f0f030003000f0f0f0f03000300a0a0a0a080008000a0a0a0a08000800
  | 1, 12 => 0xf0e0f0e0c0c0c0c0f0e0f0e0c0c0c0cc0c0c000c000c000c0c0c000c000c00c0c0c0c0c0c0c0c0c0f0c0f0c0f0c0ff0f0f000f000f000f0f0f000f000f00f0f000a0f0f000a0f0f000a0f0f000af0f0f0f0f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0af0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a
  | 1, 13 => 0xf0000000f0000000f0000000f00f0f00050f0f00050f0f00050f0f000500000000c0c0c0c000000000c0c0c0cf000f000f030f030f000f000f030f03c080c080c000c000c080c080c000c00f0f0a0a0f0f0a0a0f000a000f000a00a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0af0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 14 => 0xf000f000c000c000f000f000c000c00f000a000f000a000f000a000f000a000000f000f000f0000000f000f000ff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0af0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf050f050f000f000f050f050f000f00e0a0e0a0e0a0e0a0000000000000000f000a000f000a000f000a000f000a00
  | 1, 15 => 0x50000000500000005000000053020302030203020302030203020302f0f0a0a0f0f0a0a0f0f0a0a00000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0ac0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f000050500000f0f0000050500000f0fc0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c1050105010501050105010501050105
  | 2, 0 => 0xc0c0c0c0c0c0c0c0f0f0f0f0c0c0c0cc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f30303000303030003030300030303000000303030303030000030303030303e0e0a0a0c0c00000e0e0a0a0c0c00005050505050005000505050505000500f0a0f0a0f0a0f0a0f0a00000f0a0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a
  | 2, 1 => 0xc080c080c080c080c000c000c000c00f0f0f0f0c0c0c000f0f0f0f0c0c0c00f0f0f0f0c0c0c0c0f0f0f0f0c0c00000000000000000000303030303030303a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0ff000f000f000f000f000f000c000c005050505050505050505000005050000f0f0f0f0f0f0f0f0f0f000000000000
  | 2, 2 => 0xf000f00000000000f000f000000000000303000003030000030300000303a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f1010505010105050101050501010505b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0ae0a0e0a0e0a0e0a0c000c000c000c00a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a000000000000000000000000f0f0f0f
  | 2, 3 => 0xa0a0a0a0a0a0a0a0f0f0f0f0a0a0a0af000f0a0f000f0a0f000f0a0f000f0a000000000000000000f000f0f0f0f0ff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0f0f0c0c0c0c0f000f000c000c005050505050505050500050005000500f000f050f000f050f000f050f000f05
  | 2, 4 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ea0a0a0a0a0a0a0a0800080008000800f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0cf0a0a0a0f0a0a0a0f0000000f000000c0c0c000c0c0c000c000c000c000c000000a0a00000a0a0000000000000000f050f050f050f050f000f000f000f00f000f000e000e000f000f000e000e00
  | 2, 5 => 0xf0f0a0a0f000a000f0f0a0a0f000a000050005000f000f00050005000f000f000000000000000000f000f000f000ff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cf0f0f0a0f0f00000f0f0f0a0f0f0000f0f0f0a0f0f0f0a0f0f0a0a0f0f0a0a50505050505050505050505000000000000303000003030303030303030303
  | 2, 6 => 0xf0000000f000f000f000f000f3030303030303030300030003000300a0a0a0a0a0a0a0a0a0f0a0f0a0f0a0ff0a0f0a0f0a00000f0a0f0a0f0a0000f0f05050f0f00000f0f05050f0f0000e0e0a0a0e0e0a0a0c0c00000c0c0000f0f0f0f0f000f000f0f0f0f00000000000000000000f0f000000000f0f0f0f
  | 2, 7 => 0xf0f0f0f0c0c00000f0f0f0f0c0c0000f0f0f000f0f0f000f0f00000f0f0000f0f0f0f0f0f0f0f0c0c00000c0c0000f0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a5050505050505050404040404040404f030f000f030f000f030f000f030f00f000f000f000c000f000f000f000c00
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00003030303000000000303030300000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f0c0c0f0f0c0c0f0f00000f0f00000000000000000000f000f000f000f0000f0000000f0000000f0000000f0000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cf0f0f0f0c0c0c0c0f0f0f0f00000000
  | 2, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0000c0c00000c0c00000c0c00000c0c0000f0f00000f0f0000000000000000f0f0f0f0f0f0f0f0c0c0c0c00000000f0f0c0c0f0f00000f0f0c0c0f0f00003030000030300000303000003030000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e
  | 2, 10 => 0xf0f0000000000000f0f00000000000000000000c0c0c0c0c0c0c0c00000000f000f00000000000f000f0000000000f0f0f0f00000000000000000000000000000000f0f0f0f0000000000f000f000f000f000000000000000030303030303030300000000000000000000f0f0000000000000f0f00000000
  | 2, 11 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f000f0f0f000000000000000000f0f00000f0f00001010101010101010101010101010101f0f0f0f0f0f0f0f0f0000000f000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6820160040d0201600408864101840b82026004088042c004078042a004070441e01404850260040883c24004088401e00407034100b403020160c403020160a4048200e00403014080140180802004
  | 5, 0, 0 => 0x18100b1880140011048200200500018103017801400110c8203c2e5000b4582b008014000e03020440b500018101e15001400060402c5200500018101e1409d40008130944823500018440b0d80140006040841600500018101e10001400060407c2600500018101e0e801400060e00436005
  | 5, 0, 1 => 0x18240805801400060402c003a5000380c081a02d4001119004360050c8180a080580580006040787200500018101e1c001400000883c0200400048100b1200140006040dc1600500068101e1b001400061a8201600500018680b0d80140033040784c2450004424081900140006040984a235
  | 5, 0, 2 => 0x2064010a80140006208201600500100103f0080140c3e04060260060c81828050f0998001a15820260050001816010d8014000e0402c02245000203c26008f543206040f016016000203c131208d4000e08820640150000c121300801400060f098360a500068101e1d8014000b0086c48005
  | 5, 0, 3 => 0x18101e24801400060401c4a005000b00c080f029400030c9203c26500018100b23801400060282c024650001810450580140006220203c00500068102612801400060784826005000185608038014000604078863a5000380c0805805400060803c2600500018100b00909400060407826235
  | 5, 0, 4 => 0x13c3c2600801400060586c9c00500018900805801400080f01c480050001826010b0014001a040782600500018103712801400400402c02005000182408178014000e0302016305000189a26128014000e0303c2601500018100b2600140006058c03600500018100b2580140019091283c265
  | 5, 0, 5 => 0x18101e2d1654001a04078b000500018102f000b94000626878260050315c101e098018000e16034101e500018100b2b001400081b87848005000380c08008bd40055030201600500018100b2a00140006040780e00500018022f0d80140008298980200500018100b0014940051041403c005
  | 5, 0, 6 => 0x440c080c001400060f18c0200500018106205801400060402c0061500018101e300014000604078be00500018105e098014000604078ba00500018b80b0080140006040786c0a50004410500f001400080c04c48005000640c080c04d400060f098025b50001810370f001400060401002005
  | 5, 0, 7 => 0x18106b099854000615820260a500018240b0d8014000604098026a500020440b1200140c690402c002e6000180a1e3400540006338201600500068101e330014001a040784c0a500018101e1d82940003088ac0200500018100b32801400060406026005000441e0800801400063202016005
  | 5, 0, 8 => 0x20680b12001400060f0983623500018101e099cd4000604078e43a50001810182c001400062e0780271500018101e3800140006041143c005000181026128294000e03048100b500068566f130014001e1306c4823500018106e178014000604078da00508864100b00801800060402cd8005
  | 5, 0, 9 => 0x1810183d001400063c87802425000380c08058b9400090404cdc005000203c261202940006041e05e005031a4100b37001800060402c0077500018161b000b9400063b02016005000185614098014221904078ea016000180408008014000e0302c021b50001828080580140006041d026005
  | 5, 0, 10 => 0x1906080f001406190402c02006000183c070d8014000e0d0203c26500018166e0d80140006042081600500018100b4080140c80040782600600064101e3f8054001a0f0983600503020fc1e0080180006041f426005000181018058014000604060f800500018f61e009194000604078260a5
  | 5, 0, 11 => 0x380c081b8794000604078cc0a500020022f12001400080f220020050000d0e1e00801400080f0d8482350001816780d801400062f09836005000186e1e0d801400060404d0c00500018101e00a154005507018100b5000380c080f01d4000e03020166e500018101e2c029400060402d08005
  | 5, 0, 12 => 0x191e08098014000e030203013500018566f13029400190402cdc00500018108e008014000615a344c0050001918260080140006040786c235000380c08059e1400060402d1600500018100b27001400060402d140050001830130d801400110407912005
  | 6, 0, 0 => 0x1541c2c030203cc00040784c56120018001a040883c260030000c1204078e40060001810940089400c00070183c011b06d800060424c266e0030000c6715820260060001824080f02c00c0001a484c01128018000604078260029300122060402c020060003858060402c02c00030203c2648001800110302016010030000c1204078f8006
  | 6, 0, 1 => 0x183c360d8005cc0003048109b12801800080f26826240030001c0604078cc016000203c9a1309000c0016018100b000b980055030203c130030000c080f04d3200600018101e130a000c00030203c981b001800060407826540030001c06040784c8b6000183c971300436c0003020169600801800060f004f41b0030000c080f0992a006
  | 6, 0, 2 => 0x18101e1315800c0003078e4010d80180006510203c260030000c2b040882600603021421e3900400e0003020446b09801800080f00448a00030000c67040984a006088187c080f00400e000302026014f8018001a158203c260030000c1e058043600600018101e1327800c004e818101e00801800064e0203c260030000c1e3e00436006
  | 6, 0, 3 => 0x2a00c080580400c00030401e1e1300180019030203c2630b0000c12250784c006000194e080f09800c00030794c010d80180011030203c9a0030000c080f0c14a006000b00c085200400c00030484c250d8018000e030203c013d30000c080f04cac006000b00c1e3c06c00c00030203c015180180008110984a240030000606240784c006
  | 6, 0, 4 => 0x18101e3d0005cc000303c241e1300180006040784cae0030005806041ac02ad6002483c2600ab000c00040780236120018000e030203c0b00b0000c690402c02006000380c2b3789802c000326c02250d80180006558203c3600300154080f00448006000380c080f1f002c0007018101e1b0b980006042a43c26003000101e1309000616
  | 6, 0, 5 => 0x216c1e1309000c00030203c7c000b9800065a8203c010030000c080f04cf0006000380c085a0784cc0007018441e1306d8000e03048102612b00032060402c0200600038580604078f0c000302166a4130018002c030203c8b0030003212040784cb2600018102612ac400c00550203c01580018000e030203c7200b0001032130055e006
  | 6, 0, 6 => 0x380c084d8044ac0004099302512001800080f2e802240030000c08058986000600018101e09800c2c00030143c7200919800b9030203c010030000c08180d84a006000203cb800ac000c0001844101e00801800060407816001730000c080f0996e0060001810501309400c00030acde26000b98005103020441e0030000c080f160dc006
  | 6, 0, 7 => 0x18101e5e80400c00030203c2958001800120f09836240030001c06130044a1b6000643c260086d64c000302044370f00180006040784c015e3000ce080f098480060001828081309400c0001a483c130080180006320203c260030000c080f1c8002e6000183c261886c00c000319d761e130018002c0c8203c6e0030000c080c0786c006
  | 6, 0, 8 => 0x203c266109000c000319c101e130018002c0304810250030005806040843c006030480a080f04c00e00033043c260d80180006042083c3600300058060402cdc0060001824080f26c00c00030204c98128018000003048100b0028000c080f0998000600018109b128005cc0016018566f00801822060407802005fb8001c06040797c266
  | 6, 0, 9 => 0x8864101e1300400e00030483c130d801800060407802c400300000080f09848235000180a080580400c00040883c13120018000e090203c2612300010220f09848006000183c260d80074c000319c101e0980180006130943600173000580611078360060001986080980400c0003078dc360d8018002b0404c02240030001c06078784c016
  | 6, 0, 10 => 0x440c081107800c000a0203c26120018000e030203c6e1b30000c081309400ca6000183c266486c00c00030ac1018130018000e03021821e1330000c1e4d80436006000440c2b0400400c000001816010d8014002c030203c290030000c080f32002006000203c301b09000c00040784cc712001822190407826010038001c06630798a016
  | 6, 0, 11 => 0x380cce040784cc000701824080f09980008098044a240030005806040797c006000199a080f0d800c00030784c010b00180c48040784c13003800102600894480060000d9a080f09800c00030784ccc0d80180006558204c250030000c080f32c6c006000380c08130945cc00070b00c08110798000615820260100300058060089436006
  | 6, 0, 12 => 0x380c080f26c02c00030203c7c37001800080f344022413b0000c081e02c02006000001c060402c02a0003020a01e098018005507018101e1b30000c120407960006000380c080f3404cc0055018101e1800180006040799e360030001c06090203c136000000c080f09846a00030203c6e3d0018000e0f098021b1230000cc60f314002e6
  | 6, 0, 13 => 0x1810181309400c000f0983624000b9800066302016010030000c14028784c00600018101e3315800c0016048101e1200180019030784c1b1730001c2c0302002256000b00c081b87800c0008818100112801800061582104260030000c08411ac4c006000b00c350407800c00030203c0b37001800080f04d30240030000c2b37898dc006
  | 6, 0, 14 => 0x183c010dac000c00040784cd412001800060f09802d32330000c080f26c002e600018101e5d0c000c2c0c8180a080f005c0051030203c010030000c0f0404c02006000000c08058005ca00070183c130086d8002c0302016780030001c060f098021b600018101e391b800c00030203c2669001800030302016010030000c140407826006
  | 6, 0, 15 => 0x3640c080f00400c001601824080f00180011030203cd8003001ae08280784c006000b40c2b1300400c0615820ea1300801c002c030203c001d30000c080f099ac00600018101e09a6000c0001818561300801800060426cdc25003000580604094002e600018ce080f16000c00030203c722a001800060407802d50030000c08520046c006
  | 6, 1, 0 => 0x380c080f00560c00030203c36458018000604078cc0030b0000c08133784a00600019ba120407800c00030203c36270018000813095b8240030000c26370943600600018101e09b6000c000336c101e13001800060436802250030000c1e0986c002e60001810821309400c00030206e1e008018000e040784c24173000581e0086c48006
  | 6, 1, 1 => 0x19c2080f09874c00030203c13003298002c03078021b0030003206040603c26600019c0080f04c00c0003048101e528018000e160203c0112300022080f00448006000204c301289000c0003380101e1300180006158202630003000324a040784c0160035c0c080c09800c006f818100b008018002c030203cc90030000c083c82c02006
  | 6, 1, 2 => 0xb00c080f00484c000338c10261280180006630798a6e0030000c1e1313036006000199a081309400c00030203c0b3c00180006338203c260530000c080f2c0002e60001810266589400c000424c2601120018000e030204c6e12b000101e09804480060001956080f04c00c0007018101e098b98000604089c42600300010180f09848006
  | 6, 1, 3 => 0x1810e71107800c00070183c261806d8000811078cc240030000c1e00a94360060001810131809400c00070b00c080f00580006040894826003000220604078020060000034080f09800a000339010e6008018005507018102612b0000c6704078cc0060c8180a080f098dce00030204ccf128018000604079ca010030001c06720204c016
  | 6, 1, 4 => 0x18101e4d9b800c0000018100b370014002c030203c470030000c0841079d600600018101e7509800c0003020441e130298002c030143c012330000c120402c4c00600018441e1b06c00c00030481036128018001e131b836240030000c1e133a4360060001824080f3a000c001601810220580180006040603c1300300010820f09848006
  | 6, 1, 5 => 0x1856080f09814c000304c021b778018000e040784c6e1230000c1e7400436006000183c260d800a4c0003020440b0080180006042083c130030000006040780e0050c818101e3a84c02e000319c566f130018000e030203c0152b0005806041b84a00600019dc080f09800c00090203c247680180006043b002b00030000c480f09836006
  | 6, 1, 6 => 0xb00c1e1806c00c00030204c254580180006040794a001730000c08130949c006003d19a080f09800c0007019e6080f00580006043c83c260030000c080f04c00f160001816260086c00c0003020a01e330018000615820027a0030000c1e099b83600600018ce087809800c000701810220f0d980006008d84a1b0030000c08358784c616
  | 6, 1, 7 => 0x1824080f3b400c002a8183c260d801800060f099321b0030005806040d016006001541c080f09848c001601810017b801806190407826010038000c2b041f00200600018102612bd800c0004078b00112001800060407862360030000c1e131503600600018102600bd400c11030203c7500801c000e030784c1b2730001c06240203c266
  | 6, 1, 8 => 0x380c080f04cdcc00090203c361200180006043e402250030001c06040046c256000b00c087600400c000c8203c011b2c980006040784c840030000c080f04df00060037c0c080f004e2c000315c101e130018000637898029f003000101e098c04800600018101e133e000c000f004362476801800061582016010030000c083582c02006
  | 6, 1, 9 => 0x2148260089000c000001810370f001400060407826cf0030000cfd040784c00603050101e1304c00e00070b00c080f0c180011030203c300030000c080580560006000183c262b06c00c0003021f81e131858000604078dcb00030000c080f3ec0200600018101e133e800c0003334101e09801800060407826cb0030001c060402c4c016
  | 6, 1, 10 => 0xc08059e000a005501824080f001800060f268261b0030000c0811079fc00600018101e1b00074c00030201626000b98002c0402c02240030000c1e4d09836006000181093098c000c00030206c25000b98002c200203c010030000c1e0086dda006001541c060407826c0003020680b008018000e04078022476b0000c083a0784c006
  | 6, 1, 11 => 0x18101e1340800c0003022021e13001800060f098f01b003000101e1322c480060001856140f09800c00030884c250d8018000e030203c262b300058060f06c9c006000b00c083c09400c001601890080f0018000835898022456b0020008280784c00600018101e133fc00c000f0046c1b1200180006090203c3600300122063c87802006
  | 6, 1, 12 => 0x18101e00c1400c00550183c010d801800060407803040030000c120407974006000380c080f26826c00030203ccc1b001800060f098360030b00058060402c0200600018101e8189800c00030784c1b5b8018000e030203c9a1330000c085204c02006000000c080c04c00a0004078cc01120018000e030203c0176b00058060407800526
  | 6, 1, 13 => 0x35c0c080580400c0003022101e008d980006042343c26003000101e009e848006000380c08110984ac002a8b00c080f0018001a090203c260030003208110784cb26000b024080f2e000c0003048101e1d8018000e83818101e00b0187c080f04c002e700018101e8300400c00040784c240008d800060f0046c1b0030001c080f0046c246
  | 6, 1, 14 => 0x18101e3c2c000c0016018110a008018002b3789802240030000c08130c44a006000203c7c0089000c00040786c24000b980006040784d090030003206040786c2e600018101e3729400c0001864101e130b98000604078fe010030640c14040784c00700018101e133d800c00030203c134580180006040784c8b0030000c080f04c9c006
  | 6, 1, 15 => 0x4340c080f00400c00090204c25120018002c0f2e0021b0030000c080f006182760006410260089564c00030ac24080980180006338784c1b003000101e3900448006000190e080f00400c0016018101e2b0018000e030203c011b30001c03490784c01600018101e1342c00c000307974010d8018000e55018101e00b000101e0580448006
  | 6, 2, 0 => 0x2136011289000c000001810220580140c2b0282026010038000c080f11c6c0060001824080f10c00c0055018101e000b98000e030216c1e1330000c050f0046c466000203c2600c4164c0003020301e878018002c030203c9a0030000c080580436006000380c080580400c0087018101e00801800220f09836240030000c080f16060006
  | 6, 2, 1 => 0x9802250d89000c0602820a01e13001c0006090204c250030000c080f448260060001856130086c00c00070b0101e5c00580006040984a001d30001c06338203c26600018101e1344800c00030201626370018002c031703c010030005806040884a00600018106e1b09400c00030201601001198000e030203cba00b000101e1344448006
  | 6, 2, 2 => 0x18101e1345400c00030203cba000b980006040784d1400300058060402c6000600018101e0384c00c0016018101e00185800060407a2636003000101e5f0984800600018101e0389800c000302016d100801800067202002360030000c220f04c36006000380c120f09836c000304810131280180006110784c1b0030001c08110784c246
  | 6, 2, 3 => 0x18107b0f00400c00030503c260d8018000e030ac101300b0000c08133304a00600018101300c5c00c00030203c26148018001e1326036240030000c1e628062c0060001824080f3444ec00168b0101e00801800060407802fe0030000c1e180d836006000b00c640407800c000302210220f09980006280784c1b0030001c06068203c266
  | 6, 2, 4 => 0x18101e1346400c00030203c89098018000e03020a01e1330000c0884098022560001811180f09800c0003020441e58001800c60f31402240030000006040d016005000380c081107826c000304c02250d8018002c030216c1e0030187c080f04cdc007000380c08110784cc000309802250d8018000e0409802251230000c080f1306c006
  | 6, 2, 5 => 0x1810220f46c00c00040984a24000b98002c040883c240030000c080f46802006000203c6e1b09000c000c8181026128b9800b9200203c010030000c2b0404c002e600018101e098c400c0003014441e13119800060f344021b13b0000c1e132603600600038101e1326048c0016018ce080f001880060407826010038001c060407860366
  | 6, 2, 6 => 0x380c08098044ac00030203c26880b9800068f0784c1b00300024080f09848006000380c08130044ac000c8203c1300ac980006040dc3c260030000c080f098031d60001a38080f16800c00040784c24000e98002c030483c1b0030001c060a0203c26600100101e008d800c00030203c303d0018000604079744c0030003206040784c3a6
  | 6, 2, 7 => 0x380c080f09930c0003040101e13001800080f26c02240030000ce4040884c00600000100b0089000a00030203c0b18001800060402c4c780030000c08008956000600018566f130c000c00030786c1b2700180006240203c360030000c080f1f0600060003a3e06040784cc00030203c7c678018000008820640100280024080f04c48006
  | 6, 2, 8 => 0x440c120407800c0003022421e1300180000030203c260528005806040883c00600018111b0089400c001602002251200180006040988e250030000c080f0d80052600018101e1321800c00030203c7218001800080f0999224003000580604480020060c8180a080f04c02e0055018101e370018002c03020022f0030000c05130044a466
  | 6, 2, 9 => 0x18101e2a0d800c00030984adc0d801800060902126130030000c12044943c0060007826010d89000c0003020302609801800060407a48260030000c120407826006000784c010d89000c00030203c13000e9800060429246010030001c060f098362e6000183c260d80244c00030202625000b98000e1601824080f30000c1e1306c00ca6
  | 6, 2, 10 => 0x440c1e0086c00c000309860250d80180006950203c260030000c080f09a52006000b00c080089400c00030203cba370018002c03050101e0030000c12040784c59600018101e00ca000c0000018100b0080142206028203c010038000c0805c9c02006001540c080f0d800c00030203c991b001800060407827260030000c084d8c04a006
  | 6, 2, 11 => 0x203c01122c000c00030204c4c12801800064984c021b0030001c06040984adc60001a4a1e0086c00c0020020441e13001800060f04c021b0030000d2b040784c00600038101e0980448c00030203c362b0018000e040784c011230000c180f0983600600018101e09b3000c000701956080f09980006028203c261d30001c2c03078021b6
  | 6, 2, 12 => 0x640c080f04c5cc0007018102618095800080f46c0224003000101e1311c4800600018101e5e95800c00160183c1b000b98002c031d8101e0030000a1e13004484660006410500f09800c000336dc8081300180006044203c1300b0000c080f09a5c00600018102600cb55ac001601810340f0018000679820441e00300258060402c02006
  | 6, 2, 13 => 0x380c084984c02c000701811250f005800400409802250030001c060407826016000198c1e628c000c0004098dc251200180006410784c1b0030000c0811079d0006000191e080f09800c00030241013008018000e03020301e1330000c220f19836006000185608099b800c00040782624000b980006978203c260030001c11030203c016
  | 6, 2, 14 => 0x18101e0991c00c0001a483c011b001800081107848ed0030000c080f0042a0060001824080f16000c00000181e1300801400060287826012330001c2c030203c2e6000440c080f0005cc00030984a1b2700180006040786c0030b0000c48040984a00600019e6080089400c00030203c01580018000604078f0360030000c12040c826006
  | 6, 2, 15 => 0xc08058c000a00030784cdc0d801800060f099961b0030000c320980436006000203cc7123b400c00070183c263706d800060404cdc250030001c06042083c2660001810e80089400c00030204c2500149800060424c2600173000101e1300660006033340a080f09800e001601810256e0018000e03020441e3330003c261806c48006
  | 6, 3, 0 => 0x200225123b400c00030ac109a09801800060f0999e1b0030005806040603c006001540c081309400c00030204c991280180006998203c260030000c08131504a00600019c8080980400c001601810301280180006040784d320030187c080f1d4020070035c24081909800c00164c4101e0080180006668784c1b0030000c080f26c60006
  | 6, 3, 1 => 0x380ccd040784cc00030203c132600180006090786c1b0030001c06040784ccb6000380c081904c02c00040883c361200180006044d03c260030005806090201600600018ce080f0d800c00030204c017b801800060f04c601b0030001c080f0986024600018100b00800e2c002a8380c1e1306d800060f160021b003000101e00a9448006
  | 6, 3, 2 => 0x380c080f04c60c00160183c6e0d80180006090203c660030000c080f09a6a006000380c080f16002c001601810820f00180006042cc3c260030003c260d9384800600120101e1309000c000c81890080f099800d719098021b0030000c12040784c0a6000182408358995ac00030203c680080180006040984a560030000c087609802006
  | 6, 3, 3 => 0x18b032080f00400e00200203c13008018000e03048101e1b3000ce1a040784c00600018102600cdc00c000402c4c0112001800060407860b0003000101e099b8480060000d24220f09800c00040046c2512001800060902016010030000c67040787600600018101e00cd800c001601816010d801800110c8203c01003000101e1309000526
  | 6, 3, 4 => 0x181139008d800c0003020441e5e801800080f2606c240030000c1e1306d16006000183c130d93800c0003120101e0980180055040784c240030000c12040792e2660001810263c09400c00160181138008018000003020022f0028000c08280786c00600018101e2c0005cc0003048101e3d0018000e6b820642600b0000c6b1300436ad6
  | 6, 3, 5 => 0x1828080f0d800c0003078cc010d80180006040984a0030b0001c2c030203c6e6000440c080f1b800c00030203c269d0018002c030203c840030000c2b042e802006
  | 7, 0, 0 => 0x4f00c080f09802007000b00c08130044a0070001a3812040784c0070001986080f09802007000ac101e130044800700020d61e1300448007000640c08358784c0170001824080f0992c007000000c080589802006000000c080f04cdc0060035c0c08110784c007000000c08008d84a006004ec0c080f0046c00700018101e1331460007000000c080f3a002006000000c080f09800526
  | 7, 0, 1 => 0x187c080f098020070001856080f0980200700018106b0f09802007000183c264b00436007000203c260089000ad70001810220f09836007000380c08110784c0070035c0c08130044a007000b00c080f00400717000180a080f1c802007000183c26098043600700000101e00891da00600000aa06040784c0060001810220f04c02007000380c12040784c0170000058060407860006
  | 7, 0, 2 => 0x380c08130044a007000640c12040784c007000000c080f26826006003d00c080f09802007000000c080f2684c006000380c080f0982601700018101e0980448007000000c080f005da0060001810220f098004670001a7c080f09802007000203c260089448007000187c080f04c020070001856080f04c02007000000c080f098ac00600018106b0f04c0200700018101e134f402007
  | 7, 0, 3 => 0x640c080f09998007000181e080f0980200700018102600894004670001810fc0f0980200700018101e1304c002e700018101e8d89802007000b0101e1300448007004c40c080f09802007000000c08110984a006004ec0c08110784c0070001894080f09802007000b00c1204078020070001810220f3444c00700000101e008d848006000181026008943600700018101e1300560007
  | 7, 0, 4 => 0xb00c080f25802007000203c6f1300448007000000c085b0784c006000b00c080f04c02007000b00c080f09802007004ec0c08130044a00700244580604078020070000c0c2b0f09802007000000c080f0046c0060001810d1130044a0070035c101e13004480070000006920f0980200600018101e938046c007000640c1e13004360070000154060407802006000000c080f09800616
  | 7, 0, 5 => 0x1811080f098020070000010220f09848006018640c080f09802008004fc0c080f098020070000058080f2e002006000000c67040784c0060035c0c080f04c02007000182405040784c0070001856080f09860007000203c260086c480070035c0c080f0980200700018106b0f0986000700038101e13004480070001856080f16002007000383206040784c017000000c080f2e802006
  | 7, 0, 6 => 0x1810220f49c4c00700018101e130c04a007000000c2b0404c0200600018101e0980436007002a058060407802007000380c080f04c02007000180a1e130043600700019e6080f09802007000203cd113004480070301410a10f0980200800018101e13005a6007000640c080f098002e7000203c26008900046700021261e1300448007000000c120f09836006005000c080f09802007
  | 7, 0, 7 => 0xc0c12040784c00700018101e008d800b2700018101e1304cdc007000198c12040784c007000000c08280784c006000b03206040780200700018101e098040046700018101e7409802007004000c08110784c007000000c0811078260060001810260089684007000001c06090203c2660001810220f19802007000000c08110784c00600000102600894480060001811410f09802007
  | 7, 0, 8 => 0x380c080f50c4c017000183c260086dde007000001c060f098021b6000000c08098044a006000203c2600891da007004ec0c080f04c02007000000c08130044a006000181127130044a007000b00c080f09860007000000c14040784c00600018101e6884c0200700018101e6889802007000380c05040784c017000380c08490784c01700000101e1326048006000000c080f0c06c006
  | 7, 0, 9 => 0x18101e130065a007000380606040784c017000b00c050407802007000203c26008d848007000380cc6040784c0170001824080f0046c00700018101e3789860007000000c1e1306c002e6000005806090203c006000000c080f34402276000000c080f099300060000c0c1e13004360070035c0c080f09860007000180a080f098002e7000198c1e13004360070035c0c080f0999e007
  | 7, 0, 10 => 0xc0c080f098002e7000198c080f098002e7000000c0813095b80060001a88080f0980200700000101e09804480060001810e20f098020070001810930f0986000700000101e1300448006000203d271300448007000000cab040784c006000001c06040784c2e60000058060f004360060001810220f09800b27000640c080f098dc00700019c2080f0980200700018101e130c036007
  | 7, 0, 11 => 0xc089287802006000b00c080f02c02007000000c080f04c0200600018101e13314002e700018101e9384c020070001810a40f09802007000000c080c0784c00600018101e4b0046c007000001c2c030203c0160000022060407802006000000c08130c04a00600018101e13005160070001810260089400b2700018101e688986000700018ce12040784c007000380c080f0998a017
  | 7, 0, 12 => 0xb00c080f31402007000000c08410784c006004b00c080f09802007000000c0811078cc006000180a080f098dc0070035c0c080f1f002007000182408110784c00700000580604078002e600018101e008da8c007000181145110784c007000181026008962e0070001824080f098002770000c58060407802007004000c080f09802007000000c084984c02006000b00cc60407802007
  | 7, 0, 13 => 0x18101e131d4020070001824080f0984800700000101e130c0480060037c58060407802007000b00c083c87802007000640c080f0046c00700018441e13004360070000c32080f09802007000182408130044a0070001856081304c02007000185612040784c007000182408358784c0070051c0c080f09802007000183c260086c00277000180a080f098a8007000000c1e131b836006
  | 7, 0, 14 => 0x1824080f0984a0070000c0c080f098dc007000198c080f098dc00700018561e130043600700018d61e1300436007000000ccd040784c0060001824080f09800ad700018101e130c06c0070001810220f0992c007000000c080f09996006000000c081904c02006000001c06040784c6e6003d00c12040784c007030ac0a080f0980200800018101e3a84c0200700018101ea409802007
  | 7, 0, 15 => 0x380c2b040784c017000380c08358784c017000183c260086c00ad700018101e13314dc007000000c12040786c0060001810264b0044a0070000c0c080f09932007000000c080f04c6000600018101e008da9200700018101e0980400b27000183c260086c4800700018101e5f09802007000198c080f3440200700000aa0e030203c266000000c080f16002006000380c08110784c017
  | 7, 1, 0 => 0x1856080f098002e700018106b0f098002e7000640c08110784c0070000058060402c02006000b00c080f0040027700000580604078dc006000380c080f09802247000180a080f0046c007000000c0852098020060001810920f0046c007000183c26008943600700048101e1300448007000b00c12040784c00700018101e1352c0200700001ae0819098020060001a94080f09802007
  | 7, 1, 1 => 0x640c08130044a0070001810225d8784c007000000c080f19802006000203c26098044800700018101e68898620070001824080f04c02007000000c080f09916006000380c080f09802257000b00c1e1300436007000183c260086c014c700018101e1300618007000000c083589802ad6000b00c0811078020070001811450f09802007000000c1e008d8360060035c0c12040784c007
  | 7, 1, 2 => 0x18106b0f098980070000c0c080f0046c007002440c080f09802007000385806040784c017000440c080f09802007000198c080f0046c007000000c080f004f400600018101e13094002e700018101e1300620007000183c260086e9a0070035c0c1e1300436007000001c060407802366000203c264b00448007000380c12040784c007000b00c2b0407802007000b00c083587802007
  | 7, 1, 3 => 0xb00c080f098002e700018101e09a58020070001824080f3444c007000380c1e130043600700039ae06040784c017000180a08110784c007000181092110784c007000000c080f02c02006000b00c080f00400ad7000000c2b3789802006000000c080f1f002006000000c080f0d8002e6000b00c080f00560007000182408498784c007000440c080f04c02007000000c080f25c4c016
  | 7, 1, 4 => 0x64101e1300448007000000c084d8044a0060035c0c080f098002e70001824cd040784c007000380c080f1bc4c01700019261e1300436007000183c260086ea00070053c0c080f09802007000000c220f09836006000000c12040984a006004ec0c12040784c007005380c080f0980200700000580604078f00060001a38080f09802007000b00c080f0044a007000000c080f1c802006
  | 7, 1, 5 => 0x380c08498784c017000000c080f2f84c00600018101e37898002e7000380d53040784c017000001c06040883c266000000c260089436006004ec0c1e13004360070001810260089401527002a00c080f098020070001856080f098dc00700018106b0f098dc00700018101e008d801517000183cd11300436007000380c080f098021b7000180a08130044a007000181092130044a007
  | 7, 1, 6 => 0x3a7606040784c0170000032080f09802b26000203c2600892aa007000000c0f0f09802006000380c080f3444c01700019c212040784c007000640c080f04c02007000203c2600890015470001810220f098ac007000640c080f0980200700018101e1306c002e7001000c080f098020070035c580604078020070000c0c08110784c007000198c08110784c0070001824080f0c84c007
  | 7, 1, 7 => 0x18101e68898002e7000b00c080f004360070001824080f0986c00700038580604078020070000c0c08130044a007000198c08130044a007000183c321300436007000000cc60f31402006000b00c080f1bc0200700018101e131b84a00700018101e1304c60007000203c2600892ae007000380c080f09aac0170000024080f098480060001810930f098002e7000001c060409802256
  | 7, 1, 8 => 0x3c260086c48006000000c12040784c006000b00c080f00400467000b00c0849878020070001824080f49c4c007000000c080f098003a60001824080f099700070001824080f09916007000000c0813094002e6000005806040883c006000000c080f1b86c00600014101e1300448007000000c08608784c00600019c8080f0980200700018101e130055e007000640c05040784c017
  | 7, 1, 9 => 0x180a080f04c0200700018101e130062c0070001810920f04c02007000000c080f09992006000180a080f09802007000000c080f26c020060000000060402c02005000183c26008d836007000b00c080f344020070001810220f0046c007000380c080f0c84c017000b00c08058980200700018101eac09802007000000c120407826006000b00c080f098dc0070001810220f09800617
  | 7, 1, 10 => 0x18101e008d84800700018101e130055800700018ce08110784c0070000c101e130044800700318101e1300448007000640c080f09860007000000c1e098043600600018101e13006b2007000000c1e1300436006000001c080f098022460001856080f0046c00700018106b0f0046c007000183d271300436007000183c265c00436007000005806040044a0060035c0c080f098dc007
  | 7, 1, 11 => 0x1810930f098dc007000203c26628044800700018101e130d8002e700018ce2b040784c007000001c060407826016000001c06040784c016000380c080f49c4c01700018106b0f2e802007000380c080f0997001700000101e13090002e600018101e131b836007000003206040784c2e6000380c08ad0784c01700018101e37898dc007000000c08840784c016000380c080f09802367
  | 7, 1, 12 => 0xc080f04c002e60001824080f09800b27000000c080f46c020060000058080f0044800600018101e68898dc007000000c080f0988e006000b00c080f098f0007000000c050f09802466000b40c080f098020070001824080f3c04c00700018101e13004ac0070000c0c080f04c02007000198c080f04c020070000c0c080f09802007000000c080f00560006000198c080f09802007
  | 7, 1, 13 => 0x58060407802006000b00c080f49c02007000181022130044a007000000ce40409802006000180a080f09860007000185608110784c007000181022358784c00700018101e130053e007000b00c080f0046c00700018101e4d04c020070001ab6080f098020070001856083589802007000000c08131b84a00600018101e4d09802007000181022280784c0070001824080f098b4007
  | 7, 1, 14 => 0x18101e008d836007000380c080f0046c007000000c080f0054a0060001810260089448007004b0580604078020070001810fc110784c0070001824080f098003a70c818101e1304c02008000185608130044a00700018106b130044a0070001ab8080f098020070037c0c080f09802007000000c1e130c0360060035c0c080f0046c007000183c260086c00b270001810220f09848007
  | 7, 1, 15 => 0xc48040784c00600020441e1300448007000b00c08110784c00700018101e131b86c007000000cf3040780200600018ce080f0980200700018101e008d80046700018101e4b898020070000c0c080f09860007000203c260089000277000000c08110786c0060000080080f09802006000198c080f0986000700000101e131b8480060001810b60f09802007000001c06040784c306
  | 7, 2, 0 => 0x35c0c2b040980200700018101e688046c0070001824080f0982600700018241e1300436007000000c1e1306c9c006
  | 8, 0, 0 => 0x3021261e1300400e0003020441e1300180c080f098021b0038380c080f09802007030203c6f1300400ed7030203c2600801c5806040784c010038000c080f0046c006030203c260089400e06040784c01002b5c0c080f098022400381856080f0980200703020d61e1300400e06040883c2600801c0c080f098020013b8000c080f098dc006
  | 8, 0, 1 => 0x30203c264b00400e06040784c1300801c0c12040784c010038000c080f09860006030203c260080164e00030203c130080180006040784c01003018101e9389802007030203c265c00400e06040784c011b001c00080f0980224003018101e19098020070001810260089400d3b030203c2600801c0c080f3444c01003818101e1300400467
  | 8, 0, 2 => 0x16018101e0080180c080f0998a010038000c080f098002e601818101e1300400e06630203c2600801c000e030203c2600b0000c1e130043600603014101e1300400e06042483c2600801c0006090203c260030640c080f09802007
  | 9, 0, 0 => 0xc080f09802006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe700003f3f0003ff000000fffff003fffc0000000000000fcfc000ffffffc0000000000000fc038e6e738e338bffffc00000000
  | 0, 1 => 0x3fffc0000003ffffffff00000ffc0000000e39800000000000000000003f00ff9800000000000000000000000000000ffff00
  | 0, 2 => 0x3fffffff0000ff03fff003fffc0c000039cffff00000000000003f00e39b9cffffe2fc000ffc0003f00e39b9cffffe2
  | 0, 3 => 0x3fe6003fe33fc0fc0000fc00fffc00018c0003f000000000000fcfffffffc0003fc000039c000000fffffffc0000000ff9800fc00ff
  | 0, 4 => 0xe00f8000000003803e3e003f0fcfc0ffffc0ffc000fffc00ffffff03fff0000000000ff9b9cff8cff03fe0e73fe03fc00383800380fc
  | 0, 5 => 0xfffffffffffc0c0e39800000000fc000ffff00003f03e3ff03f0fc03f00003fffffc00000000000fc03fe7e73fe3f8c0e39b8003f0e0
  | 0, 6 => 0xe0e700e03f07fc1c1ffc0f03038e6e738ff3880e39b9ce38cfefc000ffffffffc0000000000000038e6e000e0383f1c64631c731d
  | 0, 7 => 0x3f00000000fffffcfc000003ffffffffffc000000fc000e0e000fc3f00e39800000000fffff18ffffc0c000039c03f0fc
  | 0, 8 => 0x38e6e738e3388000000000000000000e700003f0000039c0000fce00f8e000fc383f03e000000000038e6e73fffffbf0003ff000000
  | 0, 9 => 0x3fff0000003fc0e39b9c0000e200000003fffc000e39800e000e2038e0e738e038bf000000ffff0003f00e73f0000c0e39800ffff00
  | 0, 10 => 0x3fe6003fffc03f006463007300038e6ffffffffc0e39800e38c00000ff0000ffc03f1c6400000000fc0e0ffc0e03f0000039c000000
  | 0, 11 => 0x3f07e73f03c0c0fc0000fc00ff000e0e700e03f0000000003f00000000ffc0003fc003838003f0e0e38fe000000000000000003f0fc
  | 0, 12 => 0x3fe6e73fffffc00383800380fc038e6000000380003839c03f0e01ff0707c0fc00c0e398000000fc03fe600000000000380000000fc
  | 0, 13 => 0x3f00000000039c000000fc01918c01cff0003839ce38ce0fffff003f003fc0fc03ff03ff0000000003fffff000000000000fc
  | 0, 14 => 0x38e6000000000003839cffffe0fffff0000003f00ff9800fc00ff038e6000000003803e00003f000fc0f8000000003ffc7c63fc7f03
  | 0, 15 => 0xfc0000000003f3f00000000000003fe6e03fe03ff80003e00000fcfc0f80000fc003fffffffffff03000000000fc000003839c0380e0
  | 1, 0 => 0x3f3f0067ff03ff00e00f807ff03c0ff00606300701c000e0e700fc3f00fc039cfc00ff038e6e700e03800e39800ffff00
  | 1, 1 => 0x3fe6003fffffc00000000000fc00000e73f00003f03fffffc0000fc71918c000077f1c64631c730100000e700000038fc1fe0fc0f03
  | 1, 2 => 0xfffff000000003fffff9ce38ce2038e6e73ffffff803e3e003fffce3ff8f83ffc3fc0000000000000fc0f8ffffffff00e39b9fff8fe3
  | 1, 3 => 0xfc0ffffc0000000e39bffe38cfffc0f8ffc0003f00fc039cfffffffc0ffffc0ffff00e39b9ce38cfe00000e738e30000ffff9cffffff
  | 1, 4 => 0x3f00e73f003fff03e3ff03f0fc03f00003f0000c0fc0000fc00ff1ff07003f03c03f1c6400ffff00fc00000000000000000000000fc
  | 1, 5 => 0xff0000ffc000ff9b800380fc03f000000000000fffc000000ff038e6e738e338bffc1ffffc0f0303fe6e70000003fe3fbffe3fcfe
  | 1, 6 => 0x3fe6e700003fc0e39b9cff8ce2000000000fc3f00e39b9cff8cff03fe6e73fe33fff00000000000000000e700000000fc1c00fc0f03
  | 1, 7 => 0xfc0000000000000e39b9ce3fce2fc0f9f8c0fcff000003ffffffff00000003fe3003803e0000000fcfc0f8ffc0fc3f380003e0000000
  | 1, 8 => 0x38fee738ff3fb803e3e0fffffc000000000fc0007fc001ffc0003e3ff8f83fffffc0e39b9cffffe2038e6e738e338bf1c67ff0000ff
  | 1, 9 => 0x3800e738003880e39b9cffffe200000e700000000e39b9c000000fc00018c000000000000000000003fe6e738e338b803ffe003fffc
  | 1, 10 => 0xfff00ffff003fff0000631c730003f0707ff03c0c0ff9b9cff8cff00000ffc0003fff1c646300731dffffff800fc3f00e39bfce3fcfe
  | 1, 11 => 0xfffffffc0fc3f00e39b9ce3ffe2e00f8ff00fc3f00039b9c038c0003fe6e73fe33fff03ffe003f0fcfff00ffff0000c000039c0000e0
  | 1, 12 => 0xe00f8ff00fc3f000000000000fce00f8ffc0ffff00fc0000fc00ff000e6e73fffc03ffc0000fc00fffffffe73ffff880e39b9cfffffe
  | 1, 13 => 0x3f000000003fff006463ffff00000f80000fc3f00fc1c00fc0fff00000e000003f00e39800fc00e203fe6e738e33fff03e3e003f0fc
  | 1, 14 => 0xfc0f8ffc0fc0000039b9c03ff00fc0ffffc0ffc03fe39bffffffe2e00f8f800fc3f3ffc0063fc00ff038e60000000000e00000fc00e2
  | 1, 15 => 0xfc01918c0000000fc181cfc0c03038e6e70000003fffff9cff8cffe00f8ffc0fc3ffffffc630000fffc0f8ffc0fc3f3f1c64631c7301
  | 2, 0 => 0xe00f8ffc0fc3f3f03ffff03f0fc03f00003f03c0c7fc1c1ffc0f0300000e700fc003f1c00631c001d03fe6003fe3003fff9bffff8cff
  | 2, 1 => 0xe00000003f3f0003ff03f0fcfc0f8ffc0fc000000001ffc0f03038ffe738fff880fc00000000fcfc71900071cc03ffffc00000000
  | 2, 2 => 0xfc000ffc0000007fc1c1f00000303fffe738e33fff1c64631c031d038e6e73fe3f880e398000000fc03fffe738e33880000000ffffff
  | 2, 3 => 0x38e6fff8e33880ff9b9cfc00ff00000fffffffff8e3fbfcfffffee00f8f800fc3f3f03e0000000fcfc719000700077ffc6463fc00ff
  | 2, 4 => 0xe38feff38ff3f80e398000000e0e00f8f800fc3f00e39800fc0000000000000003f00e39800000000fff19003f003fc0e00000e000fe
  | 2, 5 => 0x3800e73f0038bf03fc6303ff0000000ffc0ffc03fffe3fffff0ff00000e73fffc000ff9b9cffffe2fc71918c0000007fc1c1ffc0f03
  | 2, 6 => 0xfc0ffffc0ffc007fc1c00fc0003038e6fff8fff88000039cff8c00fc00018ffffc000e3980003f000fff00ffc0000000fffc00ffffff
  | 2, 7 => 0xfc000ffc0fc0000fc0000ffff00fffff0000fc003ffc03ffffffffff8e6fff8e338bf1c646000701c03f00003f03ffc0000000fc00fc
  | 2, 8 => 0xfffffffffffc00700001f000000e3ffeff3fff3ff803e000ffff0000000003f003fc000000003ff00ffffff83ffc3fff03e3ff000000
  | 2, 9 => 0xfffffffff003fffffffffe38ce2e00f8f800003f3ffffc00000000ffffff8000000380003e0ffff0000000003f03c03ffffffce3fcfe
  | 2, 10 => 0x3fffc0000003e003f0fc03f00003f003fc0fffc0000000000000ffc000003f03fc000000001ff07000000003f0003ff000000
  | 2, 11 => 0x3fffffe0fffffcfffff003fffffc0000000ffff001c70100c700c07ffffc00fc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x669acef19653fbf9213ff49254bfffffd6bfffed36fdeca5fedaffff6d7ffffffdbf6b4a1ef6db5ff278e6e738e338bffffe10924a90
  | 0, 1 => 0xdb6537bffffdbc00001ef6db56f26084ffd24952fffffe10924a904ad28295b243ffffffe10924a90da4007bd24952e4494d4affff24
  | 0, 2 => 0xfe484ffd24952c926b21000009001253002492802dcb5fdeffff66409282809243f2debdfdeffffe6fedacffdb6d7ffffbdfffffffef
  | 0, 3 => 0x6ffeeef7fe73fd2fca0a5fc90ffd8d2838cb2c7f52b4a0a52490ff6edacad400036ff9213ff49254bffffffff6dbf6dbffbab5fe98ff
  | 0, 4 => 0xe09f8800090243827e3e027f0fcb40d7d680dbc0006dec00b6dab427bff842492a41bffbbbdff9cff6ffecef7fe53fdbb7b3b02790fc
  | 0, 5 => 0xb52d7d6a4dbc009e39a10820880ff684ffff6d5bffb7f3ff6ff5ffdbf7b7bffffffd9a6b2b02490fc27ae7e73ce3b8adebdfd0b7fae4
  | 0, 6 => 0x6edecef5be53fc7d81c1fd80f03b78f6f7bbff799bf7bbbdef9cffd84007bdb6d5bd29000a548004b278e6e428e238361c64631c731d
  | 0, 7 => 0x4bf28297f243ff46dedeafffffcfe484840924093ffffeb5fedaffe09f8f809fc3f2debde10924a809965310e69ac079a7f3fc67f4fe
  | 0, 8 => 0xb7af7e73cf3b8a4494c00924a006edacef5b653ffda6b3fe6db5fee09f8f009fc3d3ffffe10924a90fffffffffffffffdb5fffdb6f4b
  | 0, 9 => 0x909285292496409a292940000c2b72d7d6bfffc909e39a94e288e2278e4e738e138bfdb5f5affff242f684e7764110edebdf5affffa4
  | 0, 10 => 0xfffffd6bfffed24004442006300278e6fffbef7bc9e39b18e38ca04a45329529292f61c6400104210fedecffdbed7fdb9213bd49044b
  | 0, 11 => 0x27287e73443909bfeb2b5fc90ff669ecef19e53fa4494d4affff249125329649292e823c3c027f0e4f7bff842492a43025e1e027f0fc
  | 0, 12 => 0xfffffffffffffd827a3a02790fc278e6a538a238ada3d3de6ff5e68e4545549fc09dbf7bab5ee98ff6ffee842482241bb7b2b56e90ff
  | 0, 13 => 0x1200003f24090982139c410442d093938893cff09e39b9ce38ce2fffffad7fb6bfd2fca14a912590dbf7b7bfffffff46deca0b6dafc
  | 0, 14 => 0x6fdee842082242debdfdeffffe6fffffac2db6bf3ffffeb5fedafff7bff842492a43827e34027f0b4fedfc8400902424484c42906b00
  | 0, 15 => 0xfedacac09243f3fb6b35a6db5b46ffeeed7fe63ff826a3e025b0fcfedfcd69bfd6d2fdb5f5fdb6f0390050529bfd4909a3939c6384e2
  | 1, 0 => 0xd09287a9b6d7f2400454a016700e09f883d29164f61460630c711dfedfcffdbfd7fdbfeb3bdfd94ff278e6e738e338bdefff5affffb4
  | 1, 1 => 0xffffffffffffff6b5e0a56ed0ff27284e73f6519894a1210fc902448508084000066408444210630066084ef104112b84a0fe0912a48
  | 1, 2 => 0xfffffad7692b6ffffff9cf3cef2278e6e739e739bc27efea27fffcebff8f97ffc3fe400014a492500fffffffffffffc9e39b9feb8de3
  | 1, 3 => 0x240848400000009e39bbde38cebfedfcffdbfd7ffffffffffffffff49fffe89ffff19e7bbbce79cfe270c6e738e31889efff9cf7def6
  | 1, 4 => 0xfffacffff6d7ffbb7f3f527f0ff0b60001760000f6fdeca5fedaff1f60706b603c0365d6d4affff34fe484d69249400024a0002490b4
  | 1, 5 => 0x53000092801bffbbb0b798fc4bf28002400240024a000000090b78e6f7baeb78bfda1fffd92f4b6ffeeef76c336fff7fbffeffdff
  | 1, 6 => 0x6edacad400036c9eb9b9cff9ce6dad787bdbfd7fc9e39bbdef9ceffffffef7ff7bfff92121000000024084c600410000480c00900a00
  | 1, 7 => 0xfedac8400002429e3dbdce7fce6f09f9f889fcff000000a524906f01242423fe7093827e2a026d0fcffffffffffffff80203e0012048
  | 1, 8 => 0x279fee739f73dbc6fefeafffffc800505009fc0907d8101fd80503fbffbfbffffffc9ebdf9cf7dee66fce6ef7ae33ad21420a500005b
  | 1, 9 => 0x278a4e738613889e39bdeefbde6b6084f792495089e39b9cc30cc2d840018c20842498212100000006ffeee73ce33cb827efe027fafc
  | 1, 10 => 0xfffacffff6d7ff61844631c730d0120303f603c0c9efbb9cf79cf60000029400012f6146463006319ffffffc2dfebf09e39bfce7bcee
  | 1, 11 => 0xfffffffffffffede3dfdee3efe2f69fcff9bfd7f89031b18030c00fffeeffffef7ffd27fff027fafcff684fff64952c9a2939c6184e2
  | 1, 12 => 0xeedfcff5bfd3ff024a1e025b0fce09f8fa89fd7f36fca1effdb5ffb52d7d6bfffc93ffeb2b5fc90ffffffff7bffffdbdeffffefffffe
  | 1, 13 => 0x4ad2829400036e4494d4affff24009780009b42d12fcaca5fc9aff609a8e809643f2debde94fedae66fdeeef78e33effb7f3f027f0fc
  | 1, 14 => 0xb40d4d680d9402d035f5a036f00240d7840092803ffbdfffffffeff09f8fa9bfd7f36fca0e7fcb1ff679ee8420822400e88084fc90e6
  | 1, 15 => 0x3d8181dd80c03b7af7f7b6dbf0bfffffbdffdeffe09f8f949fc3fd234a021000099f49fcfe89fd7f26184443186301
  | 2, 0 => 0xe09f8fbdbfd7ff927f3f027f0fc1b60303f603c0c3d81c15900a03a60d4f719fd19b61c20631c311d6ffeec63fe72d3fffbbffffbdff
  | 2, 1 => 0x609e8a809a43f3fb7f3ff6ff5fffedfcffdbfd7fc000000f480503278f7e738f3b892fca0a5fc90ffd871910871cc53fffff5adb6f90
  | 2, 2 => 0xb4084d680494003901015000003279eee738e33c961c242318031937ae7e7bee3f899e7bab0a698fc27bffe73cf3bc80000000249024
  | 2, 3 => 0x278e6fffaeb7adbfeb2b5fc90ff0000052896d493deffffefffffef1bfbf82dfebf3fb7f2b56ed0ffd87190847148752fca0a5fc90ff
  | 2, 4 => 0xe79feff39ff3f89e39a90a288e0eadf8f95bfc3fc9eb9a10fe98a4c09782809b43f09a29210000080dbf39297f34bfd2f4a0a5ec90ff
  | 2, 5 => 0xb7aa4f7bf6d79a4014c42026b0000000528049403ffff3fffff5ffff6d7ffffffdbffffffdefffff6d871918c618c64390101f480503
  | 2, 6 => 0x24084d680494007d81c15d80a03278e6f7b8eb789bdb1bbdff9c6fd96535affffcb69e3db50a7f8a4fffacfff64976c024a0002490b4
  | 2, 7 => 0xfe4d4ffdbfd5bf6fded4affffb4fffffd42dfead3fffffffffffffffce6fffaeb7af61c646014721c5bf2b2bff27ffd2fca0a5fc90ff
  | 2, 8 => 0xfffffffffffffc790101f480503efffeff7fff3ffc6fef4affffb400000295b241be4014d4a036f00ffffffd7ffebfffb7f3ff4b65db
  | 2, 9 => 0xffffffffffffffffffffffbeffb609a8a80000361bb6b210000090ffffffc24dab63c4b4feaffff6c1120302b603c03ffffffcf7fefe
  | 2, 10 => 0x1253002db689000001e025b06c01b28002d242d006dec00924a90000007bd24952ed035e10024a001f607042402801b9212b500004b
  | 2, 11 => 0x3ffffffafffffcfffffffffffffc000014a6db5241860100c600c07ffffe10fedab4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 349 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 349 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 349 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 349 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 114
  | 6 => 761
  | 7 => 476
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x1ba3887f
  | 4, 0 => 0xf4bd7797e1d756bddc879e409e876e239ba289513d2e420a3afda33a20569134133fed650ba820750afc3c9e
  | 5, 0 => 0x9e571042959dea1f90f2a9d990da6c699088cd108d2b64498979260587f2c4f28658505b8408b60183ec2c218360a79481558cd8808cd489806dc4ab7df1a40279c9dc2478aef356771ef9c3771c701d74b4e3426d3717cd6d251d066bfb98f26b8161016abda0df66e113bd659417d15f16187d5ca7f7025c778b9a5c12183d5912d08b570938904566fb553b2dde9a3a703567396caf1a38a636c93798b8233582714532e542dc317276252f7918902f33925f2f2d74cd27f45f5e261ddc1b249d7e1a21b19d2e1d7bbbea198d87ee187434f716dc252416751eb116743286160ccf1e1312295d12427f930fd549aa0e1e3d5006dcb48e05fceb1c02ac3b83
  | 5, 1 => 0xfec65b5afeadd46ffe64bd6dfba6e3defb1e5f81fa9ef67ef346b95ff1250d6ee7c4da52e785d250e72dc8eae4a69ff4e44d82c5e40dcf3ce272c36be24118f7e0e3bb37e06414f6df2a1b45de767bcede46aeabddd4d68cdb939984d9d4b281d7699d20d63f8c0ad40eed3ad40d91f0d2c7d5bad1300adcce0b1621c7361e66c47eb32dc1845f87c064bfecbcfd01abbaf145d5b967db34b6109a84b499c519b4691b9db3cc7a99b287ada7b035da7cad2bbf69a4b96a75a4983750a4381d12a2637ea2a0cb5760
  | 6, 0 => 0x104cb5790fb6d46c0f4845790efd0e790e7ec1020e11997c0d994a400d4befcd0cb61a0a0cb143380c5ea3000bb639720ba175330a80aa0c0a2c09220a171a0f08c95f30087858d107da2fa307d5e89d07cc8ec407c094e407095dab06f8bd6406d6224f06381e050627183b0613065505cfc94c05c48a2b0599f577057fbec9055be6bc055bdc8c05250bde04f596a30469a80a04297e5a041ad1090386ebd8035d20d102f1a56f02ee013102e4440602cf468c029a76260209bc5d01fd4dba01ec2ee101ea9bce017475f4012ff42d010a368500e0d63400dcc0e8009513dd008cd74b0082dea900801e3f00668109003d3a260015a5bc0006692b00036e50
  | 6, 1 => 0x2503d7e624a43f9a246c5f6524495ef423f54c2622cbb78021571e2b21426b55212be21e20cb6e38205897a0202033551ffa75ad1ff75add1f9aee6d1f3aa7991f05e4e41dd91d001db5ae541d9a14fe1cde1a011c881dec1c5906dc1c55b16d1c055b221c0054651bf6e47d1b66da291af4975a1a92e2401a6e94021a5320cd1a131f5719fa335119a782f0198191511933cd55190dddff1905db9c18e4e40217e80db617d1c3831751932d1719a16d1702ee021700fb4216e28dcc15e82b851545c7d614d4b2251489cfe3145d3e5b14124a6013db5ac4137c91991368e6a613554fed13534d7412fc1a581205ab7f11e2d63e112c8f5910bb7a9f10b3c678
  | 6, 2 => 0x3c0289243b968f4f3b0eb1033af902df3a5efc6a3a3cdaea39cdd026397fb8e238fd825538ea72793895e290382d112937f61ac437b77e953790973a375ea68136b85b6636a90ea6366e1332354ba35b3522e1e434cd65dc346e24f633d5f4b833bc67f332e4b9aa32a6a7c131ebb33d31c96c6931c486e1317eeb37312f42c53041e84530314c562fc6e3622f3cf4a12ef108e62edd5c552eca0ab92e12bd332dd8bb682dd847892d026a9c2cfa20f32c93d2512c3c2ef52c3735b52bcd0f552b860c102b4ad0582aa4a1ed29ebb66929c187ee298afee729297695291c484a27bec68027a130a3277e130f272458ed26edf48826ca6ecb26a7bc552522201a
  | 6, 3 => 0x525170d9521cd3004fd1b14a4fa2c2aa4f6592714f41def74f3e79534f00d2814e78ea874dfa09174d78d07e4cc57cfd4c26b8294c235ece4b7963754b4ae3804b2c651e4b21a0704ac6f6d64a57339c49e9e99949b5707449ab1a4d49998a694913dfcb48c6e59e484c85214819b5bd4810444f47bc97584745424b468bc8e146612345458f7028444b082b43e9740a436e87de431cf3b942d94175421a700041e4e9c0419b7f05415429b34118545440f15ce940a49efb40962780408cc6ef40515305403457703f5acc1e3f5839ec3f57ea703f3276d93ef899ce3e1608723dd727943da33b713d79932b3cf7e42b3cd906cb3ccf0bb33c9e5de93c04834f
  | 6, 4 => 0x65670bb2654eb7ed64f1669364d219066450e60c644eabef643d701f63a68497637f7733633f1bc46293376d627559da625ec706622168a761e6d7ca61c9809d61856cbd617c07b8611210ed60d528e86040cc0e6022c58c5ebc9a965e27dd905e1ed2e65d0d9fb65cec25a65ce499895c62b2ed5c26f0565bd94e945bbf5b795b9286915b7972955b502f855af585eb5a5cf1b85a2a6e2d59ff118059dbdf65597b10cb594c65ef58ea9db25886b91658568aba5825aa4b57f69d8b56c5bbc3569c0c2d569a9f1c5674e573564c06af55b280305536805b55236b1d551f6bd354c4c239543003ea53f92c9853890b6d535e64c0533ee6ec5329311452f4c2e4
  | 6, 5 => 0x7a9f61e87a98cb6d7a69ebce7a4e55d67a1e2e1f79dfe98579ced3db79a77616794f556878c925c778624dd2785a275b783a09fb7776f83e7773e10e7757f8ab76c2c74b76904450764912377646175c7625ed6d75fdc4ff75b1025f757e3c23756b7679754dc1d875083cbe74ea75e274d6957174a4e38474708617740b734273d7bf5c73ae06487373bd0371d8b13271d4f8ef70dfaad970b092ec7049a8fe6f944c0f6f5f33a06eb1f70c6e90090c6e24439d6dbad55d6db887b86d7d42966d3ddb836d3ac4536d1edbf06cd6168e6cc4fbe86b9a22526b1bdce06af44e496ac9a0146a1ca446697eb2c268450ca6671db64466cf1f3166ad8ea6666e2815
  | 6, 6 => 0x923e7a7c91f90ba091a10f4291374066913694ae9123ea0b907aea589056e7779036886e901212fc8fd05d498f3977318f221dc68eedd2bc8eb779878e51120b8e4fce728e2dc6118ddd64498da938e88d3cb0588cd3a10f8cac7ce08a04e4458897ceac886f0e8a88632d7f87f63b4c86851d77862807bb85fd6bb385b788878597408e8592c15284ed2c45849e699d849696d0833e246482ab8ac381a75f0580de744d8082c657807f134c7ff930117f6d0b1f7f3677dc7ea131737e87b81e7e5eb1f17e37461a7dacd9be7d947d457d62955a7d3b66707d2e68bd7d18cb5b7d0f120e7d0cc1cc7cf38afd7c7ac7117c11cded7bc3c7eb7b771d6e7b44655e
  | 6, 7 => 0xa5c1afdaa57f9dada52ec525a4cdec22a453bdcfa42acc9ca42679bda3f0999ea3a9617ea3187cc6a30c47c7a2a32ab8a265c116a22e638ca1761a73a1735eb8a0d45d67a057dbef9fdb0ea29fd12ad89fb15e829f6f52749f5933b09f34c2a09f0d008d9ee96f399edcd3239e5d4a479e5110449e42a45b9e2837cc9c72aa449c3db2699c3c45df9be7da9c9ba85ec89b81d24a9ae67e279ac36bb79ab407139a782a8b99dbb55a99d43fc399a1294d998fa11098edd79498d32b0c98352369973e515896e845ab96e58ee196d6920496a2042c969b4bdc966b9e31953258b5943e0100942fa981941bc60c930f4c749302295d92fbb26a9274dee19262821e
  | 6, 8 => 0xc0c6bb49c015c6afbfcb28acbfa25034bf92f1bebf7a0d8bbf3dca8dbeda8ed8be7d47c8be4972d8be2501c8bd152898bce1403dbccb0ef5bc78d326bb16bc49bad819c4b94b7c61b85998b2b7b9446db78bb7e9b75a4d25b754a50eb71ac66cb67fe2b9b6748041b58b8b04b4fdca82b410561db3ebc255b37edee2b2a964c8b291f23ab1fa215bb1b0a0d6b17fa8dab136d6d6b10880e8b0f78795b0ab7240b0142933afd8596bafd36340af1e191eae4bcb92ae47b1a5ad157273ab97c442ab53c993ab526e49ab0576e7aad5eddbaa6d0be4aa27e3eaa945c227a8d83e35a874e735a86ad086a832e4c9a80f0b4aa7eca54aa777841ba6ca27eda61cee9e
  | 6, 9 => 0xd717d1f4d4fb1841d4cce91cd4cc429bd4a10299d494fc64d47ec6f1d42372b7d40f3fe9d3f27742d3e017ecd3b7e933d372c768d2b3f113d2633bdad245414bd1bae366d134b582d0e9a0e3d0dec005d027f4bccec89893cdd7b940cd9ef831cd6453c7cd1a0691cc717e5ecc1f2377cc0e5ac7cbe7244ccbe706b7cb1180a7cae1ed4ccad2f963ca8ff7f5ca0c7ac7c9d6232ec9551f0ec9272b50c9182312c8ff11dcc8e009c1c7c87d5dc6fb98c7c64a92acc5f85444c5eed801c5c27c56c5a754c8c5905883c4e83d42c44cc58bc430ba91c41a3991c287c195c2852d10c2268afcc2017b38c1f75dd9c17f4a58c1485827c11bfd75c10ced82c0d863ec
  | 6, 10 => 0xee0e3d00ee0c6658edb9a14aeda3603aed9eddb6ebb3215deafd09d0eaf3ee82ead2c053eac3a6ccea5dfd7ce9fe2302e9f1b767e9dcbec8e9cf4f17e9a63f74e9269d5be8ecd955e8806b54e7c4ab14e77c9ba2e7746d00e6a9cd14e65b9d67e6157938e60c9330e5f04f04e57b0ba5e544a740e475001be45affe5e3f629b0e3d52045e3af8a28e3177712e21b56f5e212b38de18fdf17e08fa3f5e0252842dffa5d8cdfa1baa5df6acd46df0605d7dedcc2c7deb3bc9ade82192dddea24e2ddca309ddd4895a6dca800c4dbd37675db1ec9fdda83d142da3be360da12bee7d9b39126d98a8064d954cbb9d91e3f96d895a3f1d850e609d81bcf7ed793bfec
  | 6, 11 => 0xff8ea8abff8b917bfe38e458fe16532efd30928afcae8785fc9d0594fc66a54dfc153af2fbff014afbf8fdf6fbe0be6dfbb4739dfb8b6d70fb415817fa99f3e6fa6a8375fa294a6cfa2241f2fa20467cf920580ff8b0e2f5f76334e3f7412531f73a998af670c03bf626d6c0f5e09760f5cd4c70f588d59af5835670f56cff33f523623df478a77ef43b18f5f42f0a88f42e5c8bf3ef82caf36f0619f3156c57f2e15081f25476f9f16d60a1f15ae712f14a353ff0d56053f0c56ec5f09c2883f05f7c13eff02db1ef63ae9cef07aa2bee941ca0ee87ff0eee6f66a7ee67f19cee5e9993
  | 7, 0 => 0x25bdc6e025ad09a3239ed24f234433722335010222ba1db9227ca276224e2fc921bafd0620fec7bd1ec8bef21ebbc7fe1eac91451d70e6021d0f26af1cf98a011cce6d5a1c7fd4ed1b1275831b06a7491af4975a1a1e1dce1a00f7961937359f19181ea5188433c317f5f79117df43a7174e619717019fdc16da8b0f15fc966e15e5177a1591b07a14501b7e13a4c8d912e3eec311d9147d1117d84d0ea25c1e0e53edc40e31fe6c0e0bfe4b0de7df710c79c2e70bc379b30ae4364a09eedb4308f51fc7086088030858044206d6224f06a815230652e92806381e0505e26ce3056645170410101903b933c802d86edd028facb101e4172800c7368e00801e3f
  | 7, 1 => 0x4538f84344e8fe0744beabab44af196a4463b84943cdcf09427b9ebf4260b939418bafcc41600f22407147b04042d75a3fdb71ed3f93e2033c149d0e3bf723813aeb3e263ab14e073a7deab83a0d165439f6e671397c1ef63977a1dc38efa002384236a83817ed5937529311368278b4363ea0bf3576ec29350a086334d4f11134a25ea634901c96348294743458409a344d270633d950b232c885a032c7f4663208548531dc96bc31d42deb317a398730bfed24301c74862fac95dc2f3cf4a12eb0c5532e36356d2e0ebae82cf6ead22ca8ecb52ba53df42aa341192a91b45b2a401790287b75b5283c9b1f27c82ae42748436a26730b352630013825f99cd3
  | 7, 2 => 0x6b99920d6b7485da683b08bf67035e496666fa1f6616008364ee58e963e3779e638b50f762b237836237e40361e434ec6158986e612e28b860d528e86055de8d60128e285f6186d85e6360a25dc9f9d05dbcaf685cd79dab5bdbba5e5b75927c5ae762a959cd1438597afee2590d583a57ce43855769c97256e4c72a568420cb557abcb155286a1d5490505752439cf95124d7dc50a7c3d5502673224fcdd1c44f912cb94f246daf4ed43b7f4e9cd5044dc77db04db83a234db619184d18717a4cccdad34c8d83924be729fa4b992bdd4b27b88f49fe200c49d0b30748b394a2486f17d848162d0446c0f05746b577e6465ab11546025d4e45634a5d454f66e1
  | 7, 3 => 0x8e89078f8e0218ce8dcd670d8db77acb8d4448e88c35c4f78a8805ea88f84792887bb32f87ff24d7876d70e286e590be85dcdae684574ada841349d283944a52831f807982e80c8e82e0e51181d68e23816b3101813d2f4b811172438048d796802ffdab8014f4177f449a067f0203f57e6092157dacd9be7da070c97d4e94aa7d25e6bd7cea3efe7c3937ae7c11cded7beb353a7b422a8c7ae7160d7a82c5b978344e507826c034777912767776f83e7716073176aee369760fbadb73b1a1cd737d8532731577ef72ecf2cc72e6ee547257cebc7109bc1970f899e66ffe11716fc3b5cc6edd27e56ec29a046e9734406e51e6666d8a14846c3d62636bf57e18
  | 7, 4 => 0xaf5ff3d7ae29b659adf49517ade89a7bade6afabad493005acf257f6ac6e6b4cac4e87a0ac3ff49aac111ef4a874a1b3a651f3fda5f907d3a58d623aa5771cdaa56c0001a54f0acfa4e3d39aa422d9b2a3533720a3443e13a2d3fe88a2b93b3ba1fb9208a18f0c7fa108f444a0ad7f65a09a3470a097e2039f909f199e190b949d8aec769d79396c9d25f65a9c90aff19be5b8609bbd1a7c9b9d1d5a9ab7efac9a5356d49a26458099f0c4ea990ee77498fdd2c6981a8fbf97047531964020be962fb24495327ccb94f7694f948258e5943e0100938d21139384321390717f2f9015f7a19009f16c8fe17c3b8fd05d498f7fbbff8f084f948ec1bec28ea71955
  | 7, 5 => 0xceeffb72ce6c705ece5802ebcdc2e1becd99213dcce7e4cbccde6d14cccdb1f3cc3c94e0cc03978acb1180a7ca018d11c9a36039c8901368c81a3cacc6278140c61f4c9cc4dd5b2fc498b4f3c43353a3c3f8c224c31ee260c3099714c22797cdc1dbd4e9c19369e0c12f2195c0d024f1bfbc8cbbbf90d5a9bf8a7398bf1e7a2ebeff8efdbea78875be56f6adbde3c01fbdd29142bdb330c0bd6f92d9bd6d6ab0bc3a921ebbfa8f1fbbe62fe1bb920fedbaa9e5f7ba756dd7b8a857b9b83df343b814b033b7de0986b7d64162b7ba0699b6fb7880b6e696feb6ac9533b37edee2b27e03f5b21f27ffb1d349e6b18409d4b10f9177b04fbf60b03219afaf7c3136
  | 7, 6 => 0xf098d230efddfad6ef7d6b35ee47ca5bee22d52dee2291b8ee0e3d00edbb1116ed813fdaed484213ecc0d984ecb0e873ec8db53febceac3cebc56f1feb631b23eac77145eac16df2eabab195eab2558fea063cdae8f0e5ade8e0e979e8a0c683e7793745e6934dd7e567c43ee47d4bd0e39f6d89e388f41be2f3d800e1f8dbbee136a523e049d22adf679b93df0605d7de436b17dd9263c7dcf592e0dc5212eddb34632dda70bb82da3681c8d9b80babd969283bd924799bd9050904d88b95bfd7d9f036d6b48571d64caa49d54b2819d4e50f83d4c2746ed456d064d4247024d3f81c5dd3b0dc4ad3259ac6d25ade2cd230a453d07286f6cf60c813cf42ac47
  | 7, 7 => 0xffbd837fff0c7c2ffe693546fb7f7199fa1244b6f941f0def9142fe4f8c72963f87ff0f8f821172af81160b4f7c973cef785d0d7f7476b78f68b80a2f5f9d2caf59f4918f4fa8aadf4c1eb9df43f5995f41c5357f4168e98f3e5eef2f3cd93e8f3913db6f184d398f13f0faaf11f3858
  | 8, 0 => 0xce6c705eacf257f68dcd670d8048d7964b992bdd2748436a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40100
  | 4, 0 => 0x610c1344c08000008020000000401000000020080000001004000000080200000004010000000000008000010040000000802000000040100
  | 5, 0 => 0x200800000000000c0000080200000000410000000020800000000000000a218240400000401000028860901000000000040000008200000000000100000000000000000000000a2182404000000000300000000000000000000400000082000000000001000000000000000000004000000000200304d12020000000000800000000000000000000000000000000000000008014430480800000000000000000000
  | 5, 1 => 0x8014430480800a218240400000000010000000000800000000040000000006000000000100000020800000000000c0000000000000000000300288609010000010040000000000040000040100000000000080000000008000000000600000041000028860901000000104000000000000000000000100288609010000000000000a2182404000000000300000000000000001040000000802000000000001
  | 5, 2 => 0x2080000000000000000000002000000410000000200800000001040000a21824040000040100000002008000000100400000000000200000401000000000000801443048080000000002000000000000000000018000010040000a2182404000000000100288609010000000000c000000000200000000000000020080000000000040000000002000004010000000000018000001040000000082000000000001
  | 5, 3 => 0x3000000000080000000004000008020000510c1202000000000080000000000000000000600000000030000000000000000000040000000000000004010000000020800000000000000a21824040000000000
  | 6, 0 => 0x100000000000000000000a0000000003000000000200000000000000001c2040000000001000000000080000000004000000000200000000000000000000000003044080000000000000000000100000000020000000000400000802040000000001000000000080000000000000000000a00000000010000000002000000284080000000004000000000300000000008000000000400000000000000000002
  | 6, 1 => 0x3081000000000040000080204000000000500000000010000000001000000000060000000001000000000000000000004000000000600000000030000003081000000484080000000002000000000500000000028000000000800000000020000000004000000000000000000010000000c20400000000030000000001000000000080000000006000000000300000000000000030440800000802040000000000
  | 6, 2 => 0x180000000004000000000a000000000400000000000000000000400000000020000000000000000000000000000004000000000a00000000050000020080000000000000000000002000000000500000000028000000001000000000020000000005000000000180000008408000008020000000000050000000002001443048080000000006000000000500000000010000010040800000000000000000003
  | 6, 3 => 0x7081000000000000000024204000000000000000000008000000000000000000000000000002000000000280000000000000001c204000000000500000000008000000001000001a2204000000000100000000028000000000c00000802000000000003000000000000000000010000000000800000c110200000000020000000000c000001c204000000000300000000010000000000000000142040000000000
  | 6, 4 => 0x100000100408000000000a0000000002000000208000000000000000000000800000000010000000001800000284080000000000000000000300000608810000000001400000000000000000005000002008100000000004000000000200000000010000000001800000000040000000002000000000500000000008000000000c00000000080000040102000002008100000000010000000000a0000000005
  | 6, 5 => 0x8000000000200000000000000000000c00000042040000000001000000000280000000004000000000a0000000005000000000100000000008000000c204000000000300000000008000000000000000000020000000000000000000080144304808000000000400000000000000000000000000000100000080204000000000000000000000000000001000000000060000000003
  | 6, 6 => 0x140000000004000000000100000000008000000000800000000020000000000000000000080000000014000000000600000000010000000001800000000000000000000000000000400000000010000000000800000000060000000005000000000180000000000000000000800000000030000000000000000000000000000008000000210200000000000000000000000000000000000000005
  | 6, 7 => 0x200000000014000000c204000000000000000000000014430480800000000040000000000000000000080000000008000000000200000000020000000001000000000140000000000000000a1020000000000800000000100000000008000000e10200000000008000000000c000018220400000d11020000000000000000284080000000000000000000500000000000000000001000000000080000000005
  | 6, 8 => 0x30810000000000c000000000800000000040000060881000000000000000000002000000000000000000008000000000000000000080000006102000002008100000000000000000000400000000000000000000000000000000000000002000000000000000000020000000000000000000040000000003000000000180000000004000000000a000000210200000000008000000840800000000000000000002
  | 6, 9 => 0x3081000000000040000000006000000000400000000018000000000000000000000000000005000000000200000000008000000000600000000020000000000800000000140000000006000000000500000000000000000000000000000040000000002000000000180000000008000000c204000000000100000000008000000000c0000000008000000000000000000000000000000000000000080000000001
  | 6, 10 => 0x80000000010000001c20400000000000000000000800000000000000000002000000e1020000000000000000000140000000002000000000000000000000000000000c0000000006000000000300000000000000000000000000802000000000002000000508100000100408000000000200000000020000000001000000000040000000004000000000100000608810000000000400000000060000000004
  | 6, 11 => 0x800000284080000000008000000000200000070810000000000400000000020000000000000000000080000000000000000000200000000000000002080000000000080000000004000000000100000090810000000000400000000060000000003000000000000000000004000000000200000000010000000001800000184080000000002000000000500000000008000010040000000000000000000001
  | 6, 12 => 0x4000000000000000000010000009081000000000040000000006000000000400000010810000000000000000000020000000001000000000080000000000000008020400000000030000000000000000000000000000004000000000100000000008000000000c000000000a00000000030000000002800000000000000000006000000000300000000010000000000400000802040000000003
  | 6, 13 => 0x508100000000004000000000200000000030000000000800000000040000000000000000000400000000000000000001000000000040000006102000000000080000000000000000000a0000000003000000000000000000004000000000400510c12020000000001000000000000000000002000000e1020000060881000000000040000000002000000000400000000008000000000400000000000000000000
  | 6, 14 => 0x180000048408000000000200000000010000005081000000000140000000006000000000100000000028000000000c00000000000000000000000000000280000000014000000000000000000010028860901000000000040000000006000000a102000000000180000000004000018220400000401020000000001000001004000000000006000000000400000000028000010040800000142040000000000
  | 6, 15 => 0x18000004840800000000080000000003000000000080000000008000000000a000000e102000000000180000000004000018220400000061020000000002800000000140000000000000000000200000090810000000000400000000000000000001000000000000000000004000000000200000061020000000001000000000040000000008000000000500000010810000000000000000000000000012102
  | 6, 16 => 0x14430480800000000000000000000000000000080000000014000000000a0000000001000000000280000000004000008020400000000010000000002800003044080000000000000000000100000000000000000000000000000060000000000000000000000000000004000000000000000000010000000000000000000140000000000000000000000000020800000000000000000000000000000000
  | 6, 17 => 0x10000001840800000042040000000000000000000000000000004000000000200000000020000000000800000000040000000004000000000400000000018000000000000000000080000000001000000000280000000010000000000000000000020000000000000000384080000182204000000000000000000008000000001000000000020000000001000000000000000000004000000000400000c1102
  | 6, 18 => 0x1800000484080000000002000000000100000000000000000000c00000000060000000001000000000280000000000000000000200000000000000000001800000000000000000000000000000100000050810000000000400000000040000000005000006888100000000000000008020400000000020000000000800000000100000000008000000000000000000008000000000c00000000000000000000
  | 6, 19 => 0x180000100408000001c2040000000001000000000000000000000000000000200000000030000068881000000000000000000002000000000300000000018000000001400000000000000000002000000000100000000010000000000a0000000003000000000000000000004000000000200000021020000000000800000000100000000000000000000500000000008000000000000000000000000000002
  | 6, 20 => 0x104000000000000000000000300000000008000001840800000000000000000003000002008100000000004000000000400000000020000000002000000000000000000008000000000100000000000000000001000001822040000000000000000000280000000004000000000000000000050000000002800000000140000000002000000000100000200810000000000400000000060000000004
  | 6, 21 => 0x1000000000000000000006000000000500000000018000000000800000000020000000004000000000200000100408000000000a0000000003000000508100000008408000000000400000000040000000000800000000000000000000000000000300000000010000000000800a218240400000000000000000000800000000100000000008000000210200000010810000000000000000000000000000000
  | 6, 22 => 0x800000000040000024204000000000000000200800000000000400000000020000000001000000000080000000010000000000200510c12020000009081000000000040000000002000000000000000000018000000840800000000020000000001000000000080000048408000001420400000000000000000000000000184080000000000000000000000000010810000000001400000000060000000005
  | 6, 23 => 0xc000000000400000000000000003081000000000000000000002000000a102000000000000000000008000000000200000000030000000000000000000000000024204000000e102000000000200000028408000000000600000c110200000000000000000000800000000020000000004
  | 7, 0 => 0x6088100000000010000000000600000000040000000000800000000000000000002000000000200000000010000000000c0000000002000000000100000000010000000000000000042040000000000000000000080000304408000000c2040000000002000000000200000000010000000000400000000020000000000000000484080000000008000000000500000000008000000001400000000080000000002
  | 7, 1 => 0x80000000004000000000000000000030000009081000000000080000000004000000000400000000008000000001400000000040000000003000000000280000000014000001c2040000000000000000000000000000000000000000200000000010000000001000000000040000000004000000a1020000000002800000000080000000002000000000200000000008000000000400000000060000000000
  | 7, 2 => 0x100000000010000000000a000000000400000000018000000000c000000000200000000050000000000800000000080000000008000000000500000000008000000000800000000020000000002000000000000000000004000000000a0000000001000000308100000000014000000000200000000020000000002000000000080000080204000000000200000000010000001840800000000040000000002
  | 7, 3 => 0x20000000000400000000080000012102000000000000000000008000000000a0000000001000000000100000038408000000000200000000020000000000000000084080000000004000000000100000000008000002840800000000060000000004000000000080000000008000000000000000000040000000000000000000040000000000000000000100000000028000000001400001822040000000004
  | 7, 4 => 0x2800000000000000000004000000000200000000018000000000000000000020000000004000000000080000000014000000000000000000010000000002000000000000000000004000000210200000000028000010040800000000020000000002000000000180000000008000000000a00000000030000000001000000000080000000000000000000000000000010000000000400000000040000000003
  | 7, 5 => 0x2800000000000000000000000000000500000000008000000001000000000040000000005000000000200000000010000000000400000000040000003081000000000100000000004000000000500000000010000000001400000000040000000001000000000100000000004000000000a000000000400000000028000000001400000000060000000000000000000200000000008000000000600000c1102
  | 7, 6 => 0x2800000000080000000000000000000200000000010000000000c0000000002000000000200000000010000000000c00000000040000000002000000000080000000008000001c204000000000100000000020000000000000000000080000000002000000000000000000000000018220400000000040000000000000000184080000000006000000000200000000018000000000c00000042040000000003
  | 7, 7 => 0x2000000184080000000004000000210200000000018000000000000000000000000000002000000000080000000008000000000800000000000000000000000000000080000000004000000e102000000000180000000000000000000a00000000040000000001000001004080000000002000000000200000000020000000000c0000000002000000000200000000028000000000800000000020000000000
  | 7, 8 => 0x90810000000001400000000020000000005000000000180000000010000000000a0000000004000000000100000000000000000000000000000050000000001000000000140000000006000000000400000000028000000000c00000000040000000004000000000100000028408000000000800000000020000000000000000000000000000004000000000200000000010000000000c00000802040000000001
  | 7, 9 => 0x60881000000000080000000000000000000200000200810000000000800000000040000000003000000000280000000008000000000200000000020000000002000000000080000000004000000000000000000008000000000c00000000020000000002000000000080000000008000000000a000000e10200000688810000000000c0000000008000000000200000000008000000000800000000040000000004
  | 7, 10 => 0x2000000000140000000000000000000200000000018000000001400000000040000000004000000000200000000008000001c2040000000003000000000080000000010000000000a0000000003000000000200000028408000000000a000000000400000000020000000000400000000060000000002000000000180000000004000000000a000000000000000000008000000000c00000000000000006102
  | 7, 11 => 0x8000000000800000000020000000005000000000200000000000000000000200000000000000000001800000000000000000004000000a102000000000000000000010000000000200000000050000000001000000000100000000002000000e10200000090810000000001000000000000000000002000000908100000000008000000000a000000000100000000010000000000800000000020000000002
  | 7, 12 => 0x10000000001400000000000000000002000000000100000000000000000000a000000000500000000000000000000c000000000200000000030000000000800000000140000000002000000000200000000008000000000000000000020000000005000000000180000000008000000000a00000000020000000001800003044080000000002000000000400000000008000000001000000802040000000001
  | 7, 13 => 0x2000000000100000000004000000000000000000028000000000400000000040000000003000000000080000000004000000000a00000000020000005081000000000040000000006000000000300000000010000000000000000000060000000004000000000000000000008000000000400000000000000000000000000084080000000000000000000500000000008000000001400000000020000000002
  | 7, 14 => 0x10000000000000000000040000000000000000508100000000004000000000000000021020000000001800000000140000000002000000000400000000008000000000c00000242040000000000000000000280000000000000008020400000000000000000001000000000040000000004000000000200000000018000000000c00000000020000000001
  | 8, 0 => 0x4000000000200000000010000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 4 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 5 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 206 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 206 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 848 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 856 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 517 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 517 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 64, 68)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340282366524797636448252308653380468736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_101438__k11_aux

theorem PEqualNP.Outside.V_meta_101438__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797636448252308653380468736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797636448252308653380468736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101438__k11_aux.upper, PEqualNP.Outside.V_meta_101438__k11_aux.lower⟩
