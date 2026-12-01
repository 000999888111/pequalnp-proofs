import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101522__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffcc0000000000cc00000000000000ffffcc0000000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000f000f000a0a0000000000000fffff000f000f000a0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffc00f000f000cc00000000000000fffffc00f000f000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffc00f000f000eca0000000000000fffffc00f000f000eca0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (74, 106), (80, 112), (82, 114), (88, 120), (90, 122), (96, 112), (98, 106), (98, 114), (104, 106), (104, 120)]
def r1sG : List Nat := [26, 42, 42, 48, 50, 50, 56, 56, 74, 80, 82, 88, 90, 96, 98, 98, 104, 104]
def r2sG : List Nat := [58, 58, 106, 112, 58, 114, 58, 120, 106, 112, 114, 120, 122, 112, 106, 114, 106, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [107967599491696]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc671cd537f83f81ef90441fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffffebefb5455fffac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (21, 53), (28, 92), (29, 61), (29, 93), (37, 53), (44, 108), (45, 61), (45, 109), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (68, 76), (69, 77), (72, 76), (73, 77), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 21, 28, 29, 29, 37, 44, 45, 45, 48, 49, 49, 52, 52, 56, 57, 57, 60, 60, 68, 69, 72, 73, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [76, 77, 53, 92, 61, 93, 53, 108, 61, 109, 112, 53, 113, 53, 116, 120, 61, 121, 61, 124, 76, 77, 76, 77, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [97982048727116, 93703791529072, 62798217366581]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa71d2b88
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033330000000000003333000000000000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0003ff0ffc3c000000ffc00f03c0cf83bb0f03c3c63ffccb32a31b76ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab0fffd4aafff0ffd7caaeab0ffd54f53d4ff83bb5f17cfd6bffccb32a73b76ffffffad6ab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (26, 58), (28, 92), (30, 62), (30, 94), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 76), (70, 78), (72, 76), (74, 78), (74, 106), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 26, 28, 30, 30, 42, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 74, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 98, 98, 100, 100, 102, 102, 104, 104, 104]
def r2sG : List Nat := [76, 78, 58, 92, 62, 94, 58, 106, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 76, 78, 76, 78, 106, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 112, 106, 114, 108, 116, 110, 118, 106, 108, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [107984846469744, 114547788237930, 66170017968186, 94687759070284, 112538183289962, 55362635844720, 59572915031098, 114547788247146, 99154122132586, 94816607825996]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 38
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6390ddde9a39e92
  | 4, 0 => 0xf3551bb37ff4843737050a9e2d96c101210151b61d726f76
  | 5, 0 => 0xfe50f5cdf5770965d06e5737bcd2ef22ae66c9b6ae029481ad3169f3ab452f4aa72de5d0a09bfaa891da134b8c02f00482059b3a7bbadaf17a46740f78c78e0a69adc0c36313682b606836b95e3e6c375a9fcc9458869b0e57265e3c54d0229a43ceeeb33fa94c343c67f9122f42c7bc2d21bdfa2c2382b01d6528c31a8e7d4c1531da431311f5510a5cef3c093034d40282e7ae01a3f8a3
  | 6, 0 => 0x77c76deb74da41bc74ad7cdb73781d18721a0e6b718be26f701639aa6ef070336b08504c6a12ba94672c3e1666e2adcd63a15aab60d0e2175e9aa0925e2e1a3a5de9309559c88df7567c2955556cd20e54a75818545b1f93535ce4495204903b4c3355634900c2cb47d0e34d449e8a5c447971ea408d27343f0e412f38ed4b97365b989035ad24d1321fc6b12f2285752ef312842ded25b22cc3c1982c0bc92f2a39445f29bc494728dd5a3c26aee9de25e0acf824ddc689233de51b2208855820b6c2f51fd30ae51d6d11611c041e2e16aba0df1361871f122e551111d0d4880bd32a630794ed7007823b9c065f8dad0466d66f045555b7017a20cc0114de3f
  | 6, 1 => 0xfaa842a3f7a7b8d0f76ec4ddf5897ae1f1baf8f2f14685faef1d8f74e9698713e6d7f8b1e42f692ee28b4b38e0379701de441b76db788d68d9d76163d7e219fbd7dcbb9cd5a02b4fd53f521ed46acb8cd3864eabd37497c9d2fd3a71d2f2f7e6cd2c8fb8cbfd79a1cba6fcd3c7524398c0e5ddb8bc2eda11bba866b2b9965a73b8114d91b71210b9b6dbedceb6213bcdb33c519db05481f6affe837baf9db1faae5a0ed7adb1ba19abe7c392aab263cfa8715d44a5fb77a3a4a4584aa419e321a37427fba1ca295ca17fd5a8990ca5d28eac80a889e759d38876d89f8870eb7687a1985283f0f7ea821fa3607e5fbfd57bebb8af7bbcf7f87a46740f78a8109f
  | 6, 2 => 0xff2151d9fdfd1678fb022fce
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db6515a17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed5037683f0f7ea77c76deb743552236b3ea21163fab46e635d6ed160b05f564900c2cb47cb630845cf79b544996c48408d2734407e18383b20f4e134e3af232faee1db2ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0151515151414141411111111000000002aaaaaaa800000002aaaaaaa8000000055550000000000005555000000000000aaaaaaaaaaaaaaaa000000000000000155540001555400015554000155540002a002a0028002800220022000000000055555555000000000000000000000000
  | 0, 1 => 0x8888888880808080888888888080808141414141414141414141414141414142222222222220000222222222222000044444444444444444444444444444444a800a800a000a000a800a800a000a00111111110000000011111111000000002800280028002800280028002800280044004400000000004400440000000000
  | 0, 2 => 0xaa00aa00a000a000aa00aa00a000a00000015555555555540001555555555556a8000002a8000002a8000002a80000055555500555555000000000000000000aa00aa0000000000aa00aa000000000155555555540154000000000000000002200220022002200220022002200220000005555000055550000555500005555
  | 0, 3 => 0xaaaaaaaaaaaaaaaa01540154015401540154015401540156aaaa22200000000222222220000000054545454505050505454545450505050a0a0a0a0a0a0a0a0000000000000000155555555414141400000000000000000282828282828282828282828282828291111111555555551111111155555555
  | 0, 4 => 0xaaaa000088880000aaaa00008888000000000001555555540000000155555556aaaa222000000002aaaa2220000000044440000444400004444000044440000aaaa0000aaaa0000aa000000aa00000155554141414141415555414141414142aaaaaaa800000002a802a800000000055005500550055000000000000000000
  | 0, 5 => 0x2222222222222222222222222222222355555400000000015555540000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055005500550055005500550000000000a080a080a080a080a080a080a080a08045544554455445544554455445544556a802a802a802a802a8000002a80000055550000555500000000000000000000
  | 0, 6 => 0x88888888aaaaaaaa88888888aaaaaaab55555554000000015554000000000002aaaaaaaaaaaaaaaaaaa80002aaa80005500550055005500440044004400440088888888888888888888000088880001414141414141414155555555555555540002aaa8000000000002aaa8000000055550000555500005555000000000000
  | 0, 7 => 0x8888888888008800888888888800880155540001414000015554000141400002aaaa2222aaaa2222aaaa2222aaaa222554455445544554455445544554455440a0a0a0a0a0a0a0a000000000000000155555555555555555401540154015402aaa80002aaa8000222200002222000044404440444044404440444044404440
  | 0, 8 => 0xaaaaaaaa00000000888888880000000111111111111111111001100110011000280028002800280028002800280028044444444444444444444444400000000aaaaaaaa88888888aaaaaaaa8888888955555401555554015555540155555402aaa80002aaaaaaaaaaa80002aaaaaaad5555555505050505555555550505050
  | 0, 9 => 0xa800a800a800a800a800a800a800a80111551155115511551155115511551156222220022222200222222002222220055555555555500005555555555550000aaaaaaaaaa00aa00aaaaaaaaaa00aa0155540001540000015554000154000000888888880000000088888888000000050555055505550555055505550555055
  | 0, 10 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555555555050505050505050aaaa8888aaaa8888888888888888888844004400440044004400440044004402aaaaaaaaaaaaaaaa22222222222222244444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x82c6034082c503408244034081c3034041c30040a080834
  | 5, 0, 0 => 0x81c48a06a141070c0d420738301a840e3001b5081c70c34a1038a320d421312301a840e38c035085c70c06a1410b180d438e14581a852a386145044c70c24a14491200d42071c3c1a840e386835
  | 5, 0, 1 => 0x81c50336a9c38e140d428216281a820e2801b504248a606a1038e100d52871c901a8546386205081c70a06a88207140d41211c31029f0a084915083851e06a14109100d428412441a820e38e835
  | 5, 0, 2 => 0x12c1c30028504ac8835081ce0a06a14109540d4f840e38528552386285
  | 6, 0, 0 => 0x15a871c3143000a0870c680d8005081c48c06c002820e39983600c8f85041c63000a88107180d80050e3863106c002820e39503600158071c301b003e141071cbd80040e3860a06c002820ebc19b6000838e14981b000a0838e1851802e041c70c06c016820e386006
  | 6, 0, 1 => 0x838e5e981b0504386110681c00504b070c06c00f85043861e6000028212441a800a0861e066d80020e30ca606c002820e39c036000838e6e981b000a0838e1e0d8005041c70d06c002841c30f036007c2820e24630004d838e180d801f0a1c70c20c00287184019b6
  | 6, 0, 2 => 0x870c3c981b000af438e480d8005041c51906c0028278388836000838918981b000a08989180d8005041c71806c0038e184130360014107180ddb003e141071c31800504e870c40c002822e386036001438e18e41b000a1038e180d8005441038c06c002820e44c836
  | 6, 0, 3 => 0x838e18981b00860838e140d801f0a1038e18c002840e3019b600161151c301b000a9c38e180d8005821c70c06c020040e386036001410738301b000a087113c0d8005041c73f06c002820e3001b600141071c30d3000a08389220d80057c1c70c06c002871c448036
  | 6, 0, 4 => 0x1038e18981b000a0a40c3c0d8005041c70a06c001071c32383600141071d181b000a0838c8a0d80040e3860300c002820ebcc836001410e14781b000a0838e220d80040e4c70c06c002820e245036007c2820e30db000a1c70a200d8000081c70a06a002820e3a2036
  | 6, 0, 5 => 0x7c2820e388b004a0838e180d8005041c88336c026040e38603600141071c201b000a083895e0d80050430c9e06c002840e388836012c1131c301b000a1c72f200d801f041c70c4cc00107189819b6001410e220d03000b2838e180d8005041c74906c0028718648036
  | 6, 0, 6 => 0x1410e9c781b003e141071c2980051c30f1006c002820e2819b600141071d341b000a0838e5e0d80410e3862606c002874638603600142071c281b000a1c48c200d8002081c70a06c002820e39b83600083a11c301b000a0848c220d8005041e40c06c002821cbcf036
  | 6, 0, 7 => 0x141071c3093000a0839c140d8005041c75306c002840e30c83600141071d381b000a0948e180d80050e3861006c001071c281806000838e22981b000a0838ea40d80320a0838c06c002820e3a8d06001414f1c301b000a1c70c2c0d81040e3860300e002821230f036
  | 6, 0, 8 => 0xa1038e5e0d801f0a0838c32c002821c30f036
  | 7, 0, 0 => 0xa0838e18bc1b803e141071c318005041c60336c16b020e3860370a083d51c301b800a1038e180d82820e3861006f0c2820e3860375a141071c301b85041c70c0741c2820e3860a06e141071c30f0370a09e071c301b85041ea0e180dc005041c70c06c141071c308837
  | 7, 0, 1 => 0xa0838e180c0385041c98e180dc2820e5470c06e002820e3850360a09d071c301b85041c70c06a1e585041c70c06f002820e3860370a082071c301b857a0838e180dc005041c71106c001071c3130360a0ab871c301b85041c70c0681c2b5041c70c06e161020e386037
  | 7, 0, 2 => 0x5043861e06c002820e246036001438e18401b4c0a0838e180dc005041c72f06c141071d4460370a0838e18981b800a0838c320d8f85041c70c06e141071c312037
  | 8, 0, 0 => 0x2820e386036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03c0e781ffc7e0f061b6c0ffc0007fff00000001ff800ffffff80000000ffc1ff83c000000001b03ff000000000
  | 0, 1 => 0x19830106dbc8780f079c73b19b32006dbd066ccb41b6f6000000601fec6600001b6c0000000601cec000000006c0
  | 0, 2 => 0xe00000781feffffffe007ff003c007800f380fff800000e00000781f03fff0380000000300c001bdbff003e007c3
  | 0, 3 => 0x7ffffc7f0fc61f80019800006db007e0f079f7fb1e03c1800003ff0f0600000e1fc3e18e31399ffffe493f
  | 0, 4 => 0x33207fe0d000fffe0003f1980007ffb0000cc801b034003ff07800f0780f07fff3bffc000781f0380f03800000
  | 0, 5 => 0xe64cd2f92427800001fffc0ffffffffff0380f039e07c0180301661cefff3fcfff909e03c0e7800f000ffc000000
  | 0, 6 => 0x19bfff86dbffff0001ff800ffffffffe0f380f038006f619b32d06c0d0780f07fffffffc000001f0000ffc1ff800
  | 0, 7 => 0x19b00c06dbd8000f01ff83819bffd7ffbfbe6fcbdfb7ffe1fc3e000003ffffffe07ff003ff006c0d060cc34186f6
  | 0, 8 => 0xffc00006db0066ccb4006f6e03c0e18031066ccb41b6c0fff32d7fffdb80fff9fffff003fffffe0ffff0f07ffffb
  | 0, 9 => 0x300c601ffc7fcff61fef600332c06dbdbffffc1ffffcfffc0e7ffffc00f001ff83ce640007924007f0fc79ff3b
  | 0, 10 => 0xfe3fcfff1ffc78ffc7fff3f1fb3ede7dfffffffff9c73b19bffd06dbdb803009e0109ffffff86dbd866ccb400000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeabd4ffa5ffdfedfbfbf7ffffeab87fff5255aac1ffa54ffffffd5b6ae55ffc1ffa7c6ab54fea5fffffaae156d80
  | 0, 1 => 0x39b32d2edbd9785f1f9c73b39b3282edbd0e6ccb4bb6f66ab54fea5ffce688a0bb6d44a1547e21ceca28020a96d4
  | 0, 2 => 0xeabd4ffa5ffdaa553e005ab803d407a49f3ffffff56dabeaa8087a5f53ffffff56dab28b10d2a5bd9aa003e00583
  | 0, 3 => 0x2a4950550ac016800bdeab87ffb51fedfbfbf7ff5e17c7c514afffffff56daba1e83818e31319775f4492b
  | 0, 4 => 0x957bb07fe9d000551e0002bbdeab87ffb5044cc80bb274957ff07fe9f37dffdffff7fffeab87fff53aaf53f405ab
  | 0, 5 => 0xc64cd2d12427ffaae1fffd4ffffffffffffaaf53fe97ff5a1747e61cef5d3bcb56909eabd4ffa5ffe55ffc156828
  | 0, 6 => 0x39b76faedbffffaae1fffd4ffffffffffffaaf53fe97ff39b32d2edbd9785f1fbd77f6a800800160255ffc1ffa7c
  | 0, 7 => 0x39b32d2edbda55ffc1ffa7cbdfffd7ffbfbeefdbffb7ffa1e83810a203fffffffffff957ff07fe9f0e2cc34b96f6
  | 0, 8 => 0xffeab87fff50e6ccb4bb6f6a0a808184310e6ccb4bb6f6fffbbd7fffdbfffffffffff957ff7ffe9fffffffffffff
  | 0, 9 => 0x6ab54fea5ffcf7cef4bfef639b32d2edbdbffffe1ffffcfffffffffffe55ffc1ffa7cc648905124017d5fdf9ef3b
  | 0, 10 => 0xfebfcfff5fff7dffdffff7f7fb7efefdfffffffffdefbbbdfffd7ffbfb08310b40109fffffffffffce6ccb4124a2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd70de3c9d697ae7065a4bd1433c9960d2ef31284
  | 6, 0 => 0xf696dadaf1c05751e399ed5fdf64ab5bcf097fc5cbfa0de6c9dcc0d1c44f0aa1b8444e32a44baa919964f33d8d5c9d228d33426f8329b9df7829dace6806fd8b64bac1cc4d2160bd47cb63081f376cbd14e06d24
  | 7, 0 => 0xffa47019ce6306498a8e20287d9312505f44859727880699
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1fffef
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (21, 53), (23, 55), (26, 58), (27, 59), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 53), (39, 55), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 53), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 116), (54, 55), (54, 62), (54, 118), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (68, 76), (69, 77), (70, 78), (71, 79), (72, 76), (73, 77), (74, 78), (74, 106), (75, 79), (75, 107), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 112), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 21, 23, 26, 27, 28, 29, 29, 30, 30, 31, 31, 37, 39, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 54, 54, 54, 56, 56, 57, 57, 57, 60, 60, 60, 68, 69, 70, 71, 72, 73, 74, 74, 75, 75, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [76, 77, 78, 79, 53, 55, 58, 59, 92, 61, 93, 62, 94, 63, 95, 53, 55, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 53, 113, 58, 114, 55, 59, 115, 53, 116, 55, 62, 118, 58, 120, 59, 61, 121, 61, 62, 124, 76, 77, 78, 79, 76, 77, 78, 106, 79, 107, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 112, 113, 106, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [109071422863984, 56209771154741, 115651594833002, 62875794829370, 97118660015948, 95791565665356, 56278725446709, 93678055279728, 56209700113466, 66362398830668, 112382909822320, 113452420591722, 66345219289164, 56450285718581, 100257945177194, 56278691493178, 97981948195404, 111296283032176, 56209769787445, 113642006662250, 56209770695733, 94687708541260]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 29
  | 6 => 417
  | 7 => 1455
  | 8 => 789
  | 9 => 46
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd251ed866fe758a955a903ed
  | 5, 0 => 0xdc014e3fd6e2f0e7d6c3cb45d41a20f0bad5c77fbac7c65bb8319cf0b27c890499d714038c9e29de88068a7d863f8e3e83d417cc7f00aad57e47262b7a9d86827361ed9b7240ef63644ab4b44ad69b0e44c2bc243cb7caf0370c26f5365552ba300da23b1d405c5c13e48cfa0dff30410beaa311
  | 6, 0 => 0x1f2649a51f0b55511eff7df71edffd7b1eaa05371e08f3a11d352c221cce6d4a1cb50fad1cb4cc031cb206781c94172a1c8bfb3f1bc3144119dbbd3517f6bf5a17d1e8d617c4a8a81781500416c44f99165b1cf416319ef41558e90714d380b114b1784314820ea51414e1fd1307cf83129ce1bf11cc76e711287d67106814891056daf70fb85a2a0f8c32a00f6786f20ed96d440dd5866d0daa372f0cf95e9b0cf587960afa3de30aefb5480a05685509f6570c06ce7c1005b6353104e9cd90048b9d380453b61d03fd8a5d03eb20ac03ead2dd037cde9902fd202c02c4c56301f0bd6601c6b5520187344000d469e4006c03da002a2ee0000efecf000c3944
  | 6, 1 => 0x491731a9465a3d974657780c455747a24535cdd44533084944f9de3544f99bf144e2d73744bc2a7444556bf5442700ee441ee5034418f5f243d4b42143d46071432f195642b483ee3ef512063df2c24f3ccfd1733bf587a33a7f17023819ed1437dc04cb37c30aa63779e3763701c3713678c22a3675fc9f362599f9350d72e83509202634463d99341312ef32ed99d630cf14013070e59f304593652fe17a492f7032ba2f6d6d2f2f3c89112e5fa44c2d7d67b82cebedb02c81572b2b9103592a8236732a816c99298e7dc426f282a026efbd1526e0b03e260e564c259638ff242868b7239b2187237f609123755032210cdca82087d7d22084373e202f745c
  | 6, 2 => 0x722f215272178974712b3a7b70b29ed17009635a6f5342b66c7a76186a9b3ad26a8e67666a8a1989695fc4eb695cd7c268fe834168a7ad9d686ad0dc685b9264675e5191645e3a13642bef3063edc52363b3995e63ab322c6382816762fe711e62b6ddff624535676244c95c61a4faf15fcc97555f860f555ed8959f5ed2fbd05e549e705ba8a82a5ba3d0825a4a4066594311d4591270ca58ed9f1758e49152586b01bb5855fc755810a8ec57e91b0f570391cf5701dc0656d911e756b4dafe5587a92f55462ff4549f2811539006145279e684521d3b9d4d70c40d4d13c4f84c1573b74bed49624bd7894f4b2065504a99e7e44a722e714a219f0049c1e48f
  | 6, 3 => 0x9c9a2b799bfb55b09aa412959959ea0498ee31ce98ea447d98e38e0996e962fb95932e609303526392c5e6c89258d53e9221512a91b719e2914964479131cc9d90f7c04490afb8a6903a97618fcfc1ca8fb12afa8f1ade0d8da759b88d6cb7d48d5c25228d539e3d8cf978fa8cdb9e198bae90d98ad6f1f68a0ff7cc8a09adad8a02b79e89a76dd9890e09fe885dfdbb87a639c6877064038756b368867234da84de777b844a5ed484479949836b2d9e833b91ee82c77cb4827d5c1a8143c1907f38fbbf7d1a92f37c933a247c1d81f77afed69c79b3603d78b78840789afcba78139d2277f079957795e54976b428a276532d06750fa1bf73dafe607299589a
  | 6, 4 => 0xc5c6f6b0c5b7ba4bc58ebae3c5031f06c4fde49ec405e489c3744c4fc2ea2ce2c11ed75ac0f6505dc06c80d9bffe0338bee86e83bd3223c4bd2f5e39bb428318ba78e074ba74c654b96108cfb952f463b91b3adcb9187551b8f5a700b8cefa3db8c7f13db8ae3536b74318d0b70fdd23b6c38d08b65ab9e9b5dd26f3b519fdd0b46a95eab3f66d2ab33791e4b2da19a8b1c02771b1375680af39238aae83a22eadf4fb33ad571d66ad56a50dacfd1881acd519aeab8f0718aa548321aa01199ca9c46b24a74b81dea6f767b7a67553c0a5f88585a2a5d792a1905331a13d2165a0951ecfa05a1352a0178bd99f84338e9f1d67019e30d2109da98f5d9cb5ef6e
  | 6, 5 => 0xe914fbc7e89e62d1e8016308e7cafcc5e7ac0757e7522591e704dad0e6b7a908e6a28b07e6284eb4e60f46c2e5df723be5d299f6e4c582d9e4c531f4e49889efe44672fae4432cace3e5d85de2747bfee1c3e00ae0a272b6e053257adfb8eed8df4548b4dcd62b64dcc95d97db32b517db285e1edb0bf9dedaca7ba8da40ab0ed9b8a395d8f9859ed65c0ef7d612e7dfd5639b87d4dd8bb7d482d852d35c4658d2f7beded2f4f953d1dae6fcd16d663ed12d4ba0cfd13b14cfa062e7cf9c87decf1a3b55cec286a2ce2f21b2ce0f6823cd9d418ccce1e61dca74b962c9ef19abc9d24ddcc99d1065c9439cb4c9385a8cc9359501c916b237c7adb079c754b2c3
  | 6, 6 => 0xff549a67ff3698dffe80fb11fe7e3586fe4f46e3fdcb68d2fd6dbd65fb2a693efa9a7e07fa701782fa1040bff9d7c235f8d1bd0bf897e84ef7e49c15f7a9c8fdf67a4650f67313e6f5d78a13f59d915ff58e194bf4f489e1f4f1b7f3f490ecd5f3fb1ec4f381d086f30afe2af1d8f7d6ef243276ee84bc7aec6d221ceb450315ea6493c6
  | 7, 0 => 0x929abb7090bc3260909518d08ec05ad089a90f10891d3ec081c9ca10812d5e4080ed28007b3f6a507a961d30798688407778738076b652007689f950710300806e6a5af06e6829306d022140696427a06702c4b06477c68064302cb0630f1ee05b64db105b0d54a0593684105856809057fc98505674f4a053fd13904d04f7504cf7e7604c8ed3704c3773004c274a20453a7160409a9b203ec7ec803e6db6103b66013039ca40c03747a5c031df0d20307533202d6b5970273eb4802309e3401d9bbc601c0a2e701b4c169016e3773016d22d9010131ed00e3454100ce5b5400cb95c900bd337000a67e33008f734a008cadbf0064240c002734cd00086ca6
  | 7, 1 => 0x1385109f13608136134c178f134bd769134b066a12ffd1d4129c1f4f1283b6f3124f981e12456c1d1243219912373fbc11eb65c011c27ca311bc74d31195832f116fd0db11523d8b11191dab110fb50c10c2f50510820ec21056daf71021df9f1019c3b41012983e10048b0e0fef18ff0fec53740f7b6c2c0f69f3ba0f6354fd0f16690c0ef32bf10e6fa2b50e150fb00dfd8ba00df55ab60deb65410d1410b50cd661dd0ccb350e0c52c6710bfe21200bd97f010b9faaee0b5dff560b5aefaf0b54e87e0b4e86960b3e5f010b37ca880b1edaba0aef37990a8a9ccb0a8910280a3f68350a35e04f0a0c35e009e8b8d709d9a2e409d6dd59098f4acd09717e68
  | 7, 2 => 0x1ea2837a1df8bd821d3c2d0e1cfaceec1cf746f51cbc460c1c9097a41c8e841f1c8d0fad1c71e4881c5e9a9f1bf5e1041baa94c31b61e0a31ad6e1dd1ace934f1abfa9ea1a9197481a8ed1bd1a8af6b41a43be921a4307a919fd9fed19f6988819edad7f19c4bac9191b9f8b19011df9188e75ed188bb0621815c0da17f6394e17e67a60179f56e0175e0d31174f4b2a173fb09717282c871727759e171304c616d5794f16aee9a816ac241d165ad6cc16550e64165248d9163d2d1715e7beba15e1007b158ea45c1565edc31528c20715104eee14e9bf2214c0bcb214be8abf14bc4ede1479277d146ac20b1424bc5813feeb2a13cca60e13b60eb113a9366c
  | 7, 3 => 0x29ffda8d29e34875295b6156293cc1c1293bf0c2293a71f9292fe97c28fc4ff828f0bc2c28e7344628a985ec2822d25f27e6dd3527c75fc527c49a3a27805611277ca5ed2757fe68274327e3267858ab265d765726332fcf2604191425bb388b25ba81a225b8ea7e259602d1252081eb250cd90024b64aa324a7126b2460f1862457c9732449b05c23daaaca23b1005b231151c22304fb0d22fcbab722ee67972290d0282281b2db227764612271615e226dbbd3221de1df21d1bb3a21833ea12180fbc1214d4358214a7dcd20ae55402086e9f02081c2252078117a201b7f3d2014f6c6200418632003596b1fcbfa8d1f13ed181efd96b61ed15e401ec9a6f7
  | 7, 4 => 0x368bdb7336269e4a36156009356e70cb356bab40352a871634b1ebf23449c641340630283403f10633a2557d3397d085338cd1a733754981334720653315346132f2976932efd1de32c06a0632988ce5328181fc327dfa05325632be31d426d331aefee331537b0f31478d4f310737b930e943c730e893b330c187483065364c2fca71a22fa1bc442f9746aa2f8cd8d72f89be502f86f8c52f5dd0b62f4f3ae72f3605002efc0c8a2ea2529b2dcd83092d8fa4172d7716ed2d65b05f2d62ead42d0d35552d054bb12cc663a72caedf972c9b14692c8ff57a2c4f33532ba205482b895bc02b4459db2ae907422ada22932aafe87f2aaf75172a7cf7832a6230c0
  | 7, 5 => 0x422a4e42421ddd7141e127b141af5a81416b7ab1415977994128b858410a807040f7fddb40cb0ceb407c8821406732c9405f465d405c40e340082aca3ff50f153fe2f8b73fe2ec543fe026c93f78b50c3ef6ebe23ecf1afe3ec2225c3e9e3d9f3e4b1ee13dfc328b3df1af803dab0aa53d9ae2713d6d90453d45f12b3d306db33d18ce7a3d0b30453cc766ac3c766e513c2e3a943c26095c3c1464d73bcbb1963bc32dcc3bc2c0873bac22e33b80d3a53b801cbc3b41eb9b3b0067963af7f12a3a6769953a268ca03a12801f3a04e49639c3ebeb39732b503969f3d6395d73d239023eba38474df537ccf38237754f5e36c2c61036b585e236b1bf2b3698b3b8
  | 7, 6 => 0x4dab52544d4045134d0167b84cfe34a34ce1f1c74cafc42b4c83a5fa4c80a1ad4c7868a14c77ba7f4c5066e54c30b8a94c0a31dc4c09980f4bd606374ba183034b5a72b04b526d134b4d97c54b22290d4b1f58a54b0bc8984b07a82c4afd6da54ab7752c4aa191504a99e7e44a8bac234a8b68794a88a2ee4a77870c4a43093d49dd75b7497d9462496f69e7496638ed494dc8ea493c1125491571a4491384b748471d16483e998a47dec64c47a4f8a146ec3db946da2e1f4634331745ccf02445a8854c459b451e45553f88453e4e0444c5664a449aec0f448c1b3543ce9078433bee2c432f857d428bfec1428814b94286ca784281e14a427d6d00424d1e51
  | 7, 7 => 0x578368f4570aca4e56cf2e8f56bd98f556b5173b56b3e7e05688b65756522feb563011c755e8acb955e5f96d55de241e55ae46e155a240695596417f55807d1f5578dbed556ef3b355699f645566d9d955440f995506e3675476faa35462dc1654357bce5430fa395428944e53fe502253e2c52953c2497f53be1ef953b74a9a53a439935340ee3e533f520a52bede43528684325283bea7522f72ed51f3d5ae51bceae6518a81b55171bdfd5149e0dc510786b5504b4d28502391ce4fdeef984fd735c54fd24aa64f95f2914f7a0c0e4f36709f4f2f8ef04eeebebe4edfaee24e67cd534e5e74484e5dbd5f4e50438c4e3728f64e04f6154deb8f024db33439
  | 7, 8 => 0x63686534631395d362fa3f2962ed7c3f62e40f5e62c5915b6279d8166268a4d762270064620d2f93620cfb8261a56128617bcd02614d255661200dca6094d51d60927ba86085b21e6062d4eb604333af6026668c5ff803c85f7348d25f57bf115ecd89fe5e253fc65e1c2fdb5dfc1d035ded0e415de5ef405dd1ec855db1f8935d5527af5c6f06355c69f2f15c5f392f5c3576125c19b1c85c16ec3d5bffbba95bf9ce315be1c1aa5bdbbd6c5bc1c96e5bc0aead5bb5aa935ba47d135b56835f5b2f385c5b21f82e5b1887d35b0e71645b0364165aa98e8b5a7d058d5a7aa1765a55f5c859c7dc1a59b96e7758b6388d5843081a57efe95c57e3f66c57b392b1
  | 7, 9 => 0x6e8b0fcc6e7d7d3d6e7094f26e6c0d696e6463096e0f47026dd475796da50fba6d49040e6cfe579d6cf2899a6ccbae7c6cc13a4b6b828e3b6b7f01cc6b34f9f16b20a8bd6b1de3326b12ba756addca896acac4746aa66de96a714c586a5d6d8d6a3c36a16a09992e69d17f0b69d131dc69cc2419699b39986998740d6983ba136931d89668f76277689d6a346884795d68825ff86849dfc2681828b0680b0fab67f50e0767bfa1ab67a33ad96782860067626fc167607f7d67501ccf674db090674794956694eb3d669225b266411bde65f834e665f0898a6599a71c6566451d64e4a61b64d17651644f5ea0644c99156409cfc16403b65763e5275863a10d95
  | 7, 10 => 0x7b34023b7b205a2c7ad2aeaa7acfe91f7aad0ea97a9564a57a94adbc7a6218ce7a6026a37a5ea1907a2dbd727a2af7e779fca58d79f31e1879a807f879945916797f781b793b1da07907e91678c3b67878bfda4378a6ad7078a2265f786ac26e77919002776d562d775bdef57713c9a176f2570576edce1f767f722f765476527570a549747cec9a7471dc89746f70fc745a372c73fdae6d73ed845973b93c3b7321822a7318b35071f0a60171d4fb0671ab5097718f5416716ac3be7141194f713c407e711e87ac70ff8aad70d40c7e708c04e0708b2064706e7105705a60a27020e91c6fc496ce6fb0790f6f61bd9c6ed9ebf36ed76ed46e93a4626e8d91ff
  | 7, 11 => 0x861c2e0f85d766e9857a9b80852758b684a63bd9848f9194847892e4845ae46884518e92840328a083d28e6d83b3d10983b1ad2183af9dc383af0ef983ad5b25839a36818395fa128378f9e68369a583834dc40283085bea826b17d78268524c8266625e82649a208215a080816731008159c9f080b06233806c4422805082fa804fcc11802d20f98023df267fd7b1b17f63ac617f480f877ed47d647ebd748f7eba98757eb5b3787eae3d617e738c597e6a77537e49a4ec7e1cc0b37e0913087ddc08ac7d475ee27d2177ed7d0d2faf7d0a8db37ca08a637c674eb07c615ab67c5e952b7c5a822b7c0960437be6b32d7bbd82d77b621a007b5f54757b4e07a0
  | 7, 12 => 0x90faa97290e37b6190864efd9045b67890243caa9021a2cd901c17b5901b65d28fead0528fe80ac78fd751e68fd40b988fb248b78f7924a88f4736618f43dacb8f203fe48f156fc48ec594d28ec322f78e51afca8e441ff08e1d882c8e112fb38e0bc07a8de4625f8da333cb8d38fc838d32f1478d30e9e78d1a424e8cd964bb8c3351a28bd8affb8bd3b9018bbf66068bb7d2648b9d7ae68b00c48f8a98c17e8a89fb07898c180c897eed53897a6cf88972a06888d88a2d88bb8eed88a2f48d88856b3a8850a225884a06e78820dcdc881bae0987ef607b87bd0df287b6a59487acb578876543ae875cc5a7875bae168698f625868b2fe38645f25586419e31
  | 7, 13 => 0x9e1fb2219e1e2fe69e176ecb9dede79d9dbfc3e49d39eba59d29df2c9d12b76f9d0e6ffe9d0baa739c05d7fc9bdb3efb9b8d484a9b7673659b7335b09b0e5f319adba87f9a8db0ae9a552cae9a3e72399a383f6a99f4be9d99a96ef699a7df6a992f409d98dce2479886f9ef9871d748983f724e9804f959980233ce9736616197047a5c96ec295d96d51fb796cda99a96cc2a1996c5f82596c5a9eb96c38503966ae86f965f42d896416d529614c0ed960ed42695d7360a95cf48e8958b1c45957ad50394edf81e93ff3e4593fa080b93d7ceca93c53f1393b4f316937bc7e492f47ab592eecc9b92cbdb9a91d10b019148ac6d913362cd9113a2ba910866ae
  | 7, 14 => 0xabcaee65ab8d39dcaab85cb7aa9420a4aa5056b2aa1d5a1ca9fd05ada9f41e6da9c9ca00a9c70475a9c19100a9be5ca7a9b13cd6a94c4446a92d2baba92d13a9a8984b13a7e9a0cba6c55a59a6971700a664adcfa641fffca5efbd1fa5ecd2b1a5ea3998a5df2d46a5d3210ea5800250a4b7ded9a4a0ebcba4536275a44db1e9a3f43a8ba37e9414a3597091a301dd4da2ff17c2a2c6791ca209c314a1f31067a1f04adca1bba7cca1b19ad6a1af4b50a147638ea1237ddaa0c97d86a0c6f477a0801229a0761805a0349ecaa010f3e0a01091ea9fee25ea9fe3b1b99fb7055e9f8d96e79f73db939f01d6f19f0120089e9e92589e7e74ea9e5494c79e4b0654
  | 7, 15 => 0xb5582c3eb4e035c3b45d2689b45b3c1bb41304f0b4098ec8b3dd09e5b3c3bd06b34f9867b33791e4b30ac071b2d23b4ab2b0923cb28623cfb2701aeeb24f85f2b2050e1db1c24a7fb1a5d129b128a6f7b125e16cb11cd10cb0b93c27b06b73f1b044a1abb03d9177b0040d53aff90b2baff6235baff5525cafe94b16afe89d7eafaa1dc6afa095e0af4ca8e9af1a5e06aedc33f9aeb1f0d4aea20834ae7097a9ae536968ae34a141adf88a58adecdff4adbefb81ad89a750ad5428b2ad3a037dad3007c6acf8891eacf5c393acd519aeacc4bd5cacbd1471ac9d4b7eac910fbfac65e7a8ac5d950eac5bd2c7ac523555ac1fcc24ac16f3faac1622fbabcbd6e1
  | 7, 16 => 0xc1609695c0c99b53c0b3447cc047c27ec042572fbffec577bffe1095bf9b2b24bf83f7c1bf7ad17dbece5cbabeb67797be86551cbe16caf7bdbd99c6bda7aab1bda223f5bd8f8998bd87c770bd816734bd1d9028bcf52ed7bc21c0afbbc864ccbbc40b66bbb0548ebba7e2a8bb70eca8bb623642bb4add57bb43544abb428318bb0557aabad91d02bace1b3bbabbfff4baa00935ba3e9c41b9ada751b9a4f6d3b94cd0e8b9375b9fb9344ae2b87a7b33b7d46b43b7c8b347b7a1f54db78e6097b77e0a4fb732ac36b71603e4b713d307b710088cb6a35d6db67ec999b62bb33ab6149251b5a4d64fb5a419bfb5a3bbd3b58526fbb57cd63cb574d8fab55bb435
  | 7, 17 => 0xcc496e56cc478247cc057ca9cbeeca11cbedf5bbcbd7efcecb9de560cb761153cb214f4fcb03894ccad1201bca9d48a3ca468591c9f7080bc9f65762c9bb2ccdc9b8d592c9b46058c97b1a82c945605bc92ddc4bc8c84686c8c49cb4c8a0bafdc813aa97c80901c9c7846e85c75b8179c72e71cbc6c25750c6ba2a7fc6b7e4fdc67ed741c66feddcc61e73d1c5bbbe75c5aee630c56fb8e0c56630fac55a2346c537b917c5321e52c53154c8c522a6e1c4a44610c4a1cf13c4a11116c490a242c43be9b6c42598aac3fe2697c3a53f24c3376a2fc2e1adf6c2dee86bc2d8d9ffc24e5a2fc244f79fc2043e02c1ef4465c1dcdf04c1af5cdcc19019f2c18d7345
  | 7, 18 => 0xd8034276d7c0e84fd79fc674d77f6fb6d739dc77d72631afd71006a7d70bc4e8d7081d77d6cee20ad69fc53ad69cffafd633f60ad63069a2d600ba5dd5fe0f03d5c560ccd52c3a82d4fa2533d4f3ebffd4550fcad44bf036d43ee6d4d42f741dd40d082cd3e51f19d39c51fed39c40ead34c6c91d30e7a80d2f57a52d2b771aad275bea4d2619864d25ed2d9d240b5b8d202a09cd1eeb3c6d1d9204fd1a91410d16d7dc2d140a754d130158dd0ca075ad02833bacfd9e847cfcce651cf8fac33cf47edd7cf38cdaacf007eb0cefcf6b9ced644e2ce30afc8ce2a00c4ce143b7dcda85886cd938fb9cd886acdcd679067cd2dcdf1ccb0237dcca9240dcca779c1
  | 7, 19 => 0xe01c9ac7dfdf8bdfdfc005fcdf6f9a27df565032df4ebc90df358e02df270ef9df0df2f6dede61eade6cf44bde50faa1de096a95ddf1c139ddd94bbdddb4559edda7b50cdd5f9754dd5737c6dd4a099fdd455094dd0fc000dca588b8dc9f5b07dc9a3549dc826413dc40dd8fdc2a033fdc2300fedc203b73dc198727dc0b7ceedc022e61dbef145fdbd9488edbd85042dbd68303dbcca982dbbbd8b2db6cb036db57c61adb2d4183db2135bedae8fa02dad3b4f7daca7ba8da706628da0c126eda094ce3d9ec8cf9d9cd7083d9c529f5d969bdaed95c77e4d8c02ba6d8b84927d8b3a6c1d8988e19d896998dd895c88ed84d5983d84a93f8d843d19dd82b1f97
  | 7, 20 => 0xea5ac554ea2a57a9ea0e9b62ea03d252ea010cc7e9d2a346e9220671e8c0b657e8b96856e8a85c02e8975068e878840de84f7ceae7e545a2e7962871e7889a4fe74ea068e74bdd42e72990d9e6e9c486e668c321e603d098e5fb1fdbe5d3c32de5d309aae5abbc3ae592816be5714e56e542d710e52a800ee519b546e4e67999e485ba91e47c4251e47238f8e44b8c35e44b1e65e44858dae3fe676ce3f062c0e3e02e5be3dca0a4e3db78dee3d9d697e36cade1e3592ad3e31ab5a9e2f3e19fe2dbfd61e29b2344e21090ece1e899f6e1db59c8e1db0a1ce1da975ce1d7d1d1e19c86b9e16b748fe163807ae13de105e1366727e08e32fbe045310ae02ea024
  | 7, 21 => 0xf4dc82a0f4d3bca8f4cad83af494a606f48dc47df481db33f4328f65f417d57ff3a53ff6f3340a00f2f19ae5f2cf0fadf2967310f264f621f2536c16f2366f09f22a0267f1ee5b8bf1e89c18f1e5d68df19ff405f0e6f45bf0c0c958f0b3f493f09c7637f08555aff0759afdf05a6807f05630cdf024e4b7efeb3a30ef189e53ee9f484bee936416ee84adb0ee587d50ee3ddd87ee0f2c2aedc8dd90edc280a3edbdd211edb1d2a7ed9e5d65ed970bf3ed8889f2ed853575ed4a3ecaecc76e41ecc76811ec85960aec1a5c24ec0c0acfebea2dceebdb1f48eb50b2f4eb477ce2eb1ba777eb1411dceb08c03aeb05faafead474f3eab89a10ea9e88f2ea72a264
  | 7, 22 => 0xffb18372ff58593dff237150feff169ffee7a18bfed5ea95fe865171fe3e28e3fdf80596fd9c6aa0fd942647fd3d5f87fcd36892fcb043e9fc792c06fc6db308fc6a6169fc67ec09fc5978d2fb44f4a7faa06856fa6d2ca9fa5c4485fa2dda45f968ac25f9573119f926833ff8b68fc1f8aa079bf87c35dcf870220ef860be5ef85763bff8458c3cf7bb82e7f7ae3510f7a652a3f7a0f4e2f783f96ff7481018f6fc0241f6b7773af67d1524f63405ebf5ef30d3f5466ae0f5353541
  | 8, 0 => 0x20d44a15209f6777207f55312073dbac1f233dd11f1de2f31d6cc1251d29cf891cf51ab41bcad3701ac0a6871a69146e19cec221194af0fa191da05119056fde17beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b0aa6913741cbf12afea6012034bf411a74fbc1134d98b10fb98ac10cf47f7100673930f6354fd0dadfa5a0c7ea7a60c7be21b0c5d09e50c3965cf0bfe0a830b0609310a944c7d0a7c280e0a1fa6d609de22d109362f25090539cd07778738072f7f9a0630f1ee04e2615e04782a1603ec7ec8039fa6b502c61e3b0223e09702211b0c0207384501203cb5011ae94c00274461002734cd
  | 8, 1 => 0x35d682b234f2412834ee810e3415ef4933b1eab833af252d3380ffa7333debc03320e7c332d3b478326090e23242a89b316461b03157935130f8a76830ef0df92fd2bb572f636d592f407caf2ecb0af82e8161812e5ad0f42de250752dc2dfc42d8fa4172d85324f2d5db3a82cfa0dc62c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28ca801e28c93b4a28c7ba9327b71d742788a41f26c984a326c7b76426bddde326bb18582651bd62263c19f42617efd52603f20d25b8ea7e25050bbd24bbdf5924582c8423d66c0123d4433c23c8f7f1237cdf75211ed87820e98c7920e76f1520d53b2f
  | 8, 2 => 0x4f47666b4ef8d9b44d654bd94d625a1e4d1f0d0a4c976bcf4b7de2204a80849f4a46c8134a3e1242497785d24974c0474942a33448c49ed048812873485d335648262bfc479eb2bf479b573f4747e7a847311ff74729fcca4719203d46a7880d467d24f3462e36a1454ab35b451c491b44a1f912431145a44210a9cf41bedf3841a8ab9b41a5e610416b83fa41579f7d4129e34b40bb7374404bf1993f6bf1183f3c68383f2f8ff33f236fb03ee651823ea9d6383e8e344a3e70b6583d4090303cd658e83c82caf53c1a0eb13b6409d33ab903833969f3d6394fb8b4394f0793392c4c5d38b59803379bce5137933a553758d8c136703f8936650291360b2631
  | 8, 3 => 0x623d59bb61da8d7c61c4ca0961aab76f619d587e61705634616e6cfb61437d3a60de9ed75ffebdc45fe8db155fd157055f42f66a5ed814615e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c84385a5c83f2055c5f392f5c5e68305c5260ea5c13339a5c09abb45b4549cd5b104e755b03cc9f5b0107145abc8ed05ab1743c5aa50f235a659f515a3189ca5a079d6d5a04d7e258d9d41758afec955843cc1456cab36256bc14ea5627727b555817c954faa4b6536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab518776db5184b15050a4bc874fd86023
  | 8, 4 => 0x75c248c775ae762f757993917546e97a749a9120744b2fc67432ac4a74211ddd741e585273ed845973d6544573c806ee739aba4d72f0848b723112c2712eded37124643071219ea5709f29e0709007b36ffb47d66ece9a516e9f6f316e6463096dedef186deb298d6ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86ca5b7746c7230226c6fb5386be59fe46bc50eb06ba28d866b6945db6aef6af06aad1ab569a020e96990f250698745fb68cac9576810f87c66a00faf669636966633c4bb661c891c65a9e55465a3f96a65a071736589e6d0657e3cb1650d0185648b31c7640b0b2163e72fb7637cf86f62ece91062e4a8246256236e62407f8b
  | 8, 5 => 0x86b12f5d869920c38679d8ee863e8dca85618e7784a4eb098494356b846c584a845f52cd84554d618429fe238379858d834f78638335bccb82912c538245fc6c81825f16817d0fd4817a4a4980f8674380761e00805cdfa17fdacc907f4e6f717eb1fcf27e7070f57e66cd0b7e439ce07e29b6107e29734e7dbe67387cc55b347c9d6db97c6652a27c5cd0ed7c5b23ec7c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a4f05177a4a86af7a0189a879fca58d79e4cdcf796de2c779413ee278bbf1df789c2ad678684b4e781bbe887806fb3477eaa2287761408c775fe21d76f5200b7656ba3b76104223
  | 8, 6 => 0x961097e395f6170295b644f0958b1c459579d74f9529cc2b95244d0694ba15be943c37c09403e07a93ef512a93b4f316936e5d7d92e0a5cc92b76c1d92962d02925f47ca924c0e4492251e769176e311913ca0a890f3b9b090e1f93d90bb5efa9016997d8fd5b8278f76f72b8f0439188ebfc4d98ebcff4e8e51afca8e446f9c8e2d228d8e2a5d028d9f7cfb8d7050208cf9d90f8cf5db518ca426748ca08ee28c39ef2c8bf9ac1f8bf8ef468bd8affb8bd5dd3d8b313f378af95f2b8af699a08ad60a1f8a80765f8a59084f8a4c21108a31c07589e55ab889a28962890870db888c16d288895147887fc3178836d17687d44ae6873abcfc873a781286b3f4e8
  | 8, 7 => 0xaa8f5ebaa9dcb0daa9167427a90a9eb1a8a06769a87d0737a7b45779a7451c10a6ccf1cda6ca2c42a6c55a59a69ea38aa6132c8fa609bc34a5979a20a54897d8a5131d6fa3bc95ada2dc573ea2856c09a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9eb37de09eb0b8559e7fde839e57715f9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9c702a6a9c5450049b2729919af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99563c299953801d992597cc9856c76d980b978697f29c199771d60e976f1083973ed5bb971b78fa971576b397079ec696f806e596bfd52d96207c3896135d6e
  | 8, 8 => 0xbc2f8825bbec2fc5bb73ec4ebb5aa7dabaf6b536bac7e909ba7e2584ba6412eaba547b15b97c442db9797ea2b94a71c2b9344ae2b91526ddb8a6039ab7f3667ab7304f88b6e81122b6b87180b6ad522db574d8fab3a73663b38bd90ab36f1e86b359fd8cb34f9867b3294770b30751c1b2fc440cb2f97e81b2eae545b2b08fa7b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0def860b0ba412eb07786a3af3dcd76aed3962eae99b408ae42d19aae04ca34ae0204a9adeac070adb40031acf8891eacf5c393ac857047ac4113c9abd6dc81aba938e9aba72f48ab8d39dcab8343f3ab5143c1ab346810ab31a285aaf8f363aae93829aae6729eaaab0016
  | 8, 9 => 0xd0ca075ad0c5d5bfd0a58c92cf7e006aceeac8afcee4c0d7ce88a557cdfdc547cb9ed109cb56f0a8cb10881bcaa8a944ca6f605dca247a61c9dc7472c9c5b1c5c9c2ec3ac9a9074bc99f71c2c9723d2ac963e4c0c95ae30ec949d226c93813c2c8f9ad78c8df9adec88e04d1c8056c20c78ef939c74fc98cc749d4ecc6d9260ec665ab70c6160ec4c5abd77cc57e8c6bc4fea445c4c3a943c3a8c66bc397e1d1c397ce49c3951c46c33e8f23c25b793ec24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c1666d39c1162fb5c0b1d38bc01f313fbf6310eabf604b5fbf4b6b8dbf344d4bbe9151c1bdadf2e6bd29a123bceb6dddbca76cc7bc99bf6dbc61b383
  | 8, 10 => 0xe548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e231d891e1e9a166e1b418c1e19a597ce17f6a1ee11b01c6e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3da67937eda3bba91d9d02d79d980a4dad965f631d92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d64c5e49d5a17579d57b2f68d56e1b5dd4f48d21d4950c5cd46d5c29d4289873d3e96be5d303e22ad2ef3c3dd2e7ae7fd2244e5fd2239776d220727dd2093797d18f0176d170931fd134612bd1300d07
  | 8, 11 => 0xfa7fc083fa3b72c5fa15893bf9305a69f8213c27f81e769cf7c38884f7705476f6ba45b7f6775773f65a6128f5fca222f5d284e5f589f083f50052a3f4e5aef1f4a27137f498f3c6f43ab31cf42ebc7ef2d80fa1f29d48ebf2301733f1551f9cf0ca0198f0af7675f09436ceef8f5aa1ef56e089ef463ff4eee682d4ee9ef714ee936416ee43f5cfee18f3a5edaebc5ded6113afed4cb68ceb9a0147eb94363ceb6e52dfea5ac554e9b49d18e9b0e5b2e9ac4e8ae98d012ee92179cde8b74285e8975068e81538b7e7ab016fe7a23e5ee7919837e6c9add1e6b6c017e65117a9e60659a2e605e7c2e5e6e061e5d309aae5ccdce0e5ca1755e5b3348ae59bb07a
  | 8, 12 => 0xff42f187ff27f417feb4916afea82cddfe9888c1fe4a5a22fe2600bafe1aa226fdf39789fdcbb131fdae81a5fd6648a9fcfd74c7fc519ce6fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe01b008ce0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7faaa179779904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b0251acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fc00f000f000ec00ec00a000a000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00ff00ff00ff00fcf0fcf0f0f0f0f0eca0eca0a0a0a0a0ffff000000000000ffff000000000000fc00fc00f000f000cc00cc0000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc00000000a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000ffffffffffff0000ffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fcfcfcfcf0f0f0f0ececececa0a0a0a0ccccccccc0c0c0c0cccccccc80808080fcfcfcfc00000000ecececec00000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ff00ff000000000000000000ccccccccccccccccccccccccccccccccfffffffff0f0f0f00000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c003ff03ff03ff03ff13ff13ff13ff13ffcc00cc0000000000cc00cc0000000000
  | 0, 3 => 0xffffcccc00000000ffffcccc00000000cccc0000cccc0000cccc0000cccc0000ff00ff00f000f000ff00ff00a000a0000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0000000000000000fffffffffffffffffc00fc00fc00fc00ec00ec00ec00ec0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000
  | 0, 4 => 0xffffffff55555555fffffffff0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a000000000ffffffff00000000fffffffff0f0f000f000f000f0f0f000f000f000cccccccccccc0000cccccccccccc00000000ffff0000ffff0000ffff0000ffffffff0000cccc0000ffff0000cccc000033333333ffffffff33333333ffffffff
  | 0, 5 => 0xff00ff00ff00f000ff00ff00ff00f000fcfcfcfc00000000cccccccc00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000fc00fc00fc00fc00cc00cc00cc00cc00ffffffffffffffffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcecececececececec
  | 0, 6 => 0xfcfcfcfcf0f0f0f0cccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000ffffffffccccccccffffffffcccccccccc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc000000ffff000000000000ffff00000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0000000000000ffffffffffff0000aaaaaaaaaaaa0000ccffccff00000000ccffccff00000000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ffaaffaa00000000aaaaaaaa00000000ff00ff00ff00ff00000000000000000033333333333333333333333333333333
  | 0, 8 => 0xffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccccccccccccccccc00000000333333333333ffff333333333333fffff0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff00ff00cc00cc00cc00cc00eeaaeeaa00000000eeaaeeaa00000000
  | 0, 9 => 0xaaaaffffffffffffaaaaffffffffffffffff0000ffff0000eeee0000eeee0000ffffffff00000000aaaaaaaa00000000ff00ff0000ff00ffff00ff0000ff00ffccc0ccc000000000ccc0ccc000000000ffff0000ffff0000ffaa0000ffaa000033003300330033003300330033003300ff000000ff000000ff000000ff000000
  | 0, 10 => 0xffffff00ff00ff00ff00ff00ff00ff00cccccc00cccc0000cccccc00cccc0000cc00cc00cc000000cc00cc00cc000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffff00000000eeaaeeaa00000000f0a0f0a0f0a0f0a0e0a0e0a0e0a0e0a0ffff000000000000aaaa000000000000ffffffffff00ff000000000000000000
  | 0, 11 => 0xffffffff00000000ffffaaaa00000000cccccccccccccccc8888888888888888fc00fc00f000f000fc00fc00f000f000f0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a00000ffff3333ffff0000ffff3333ffffff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000
  | 0, 12 => 0xeeeeeeee00000000aaaaaaaa00000000afafafaf00000000afafafaf00000000f0f0f0f0f000f000f0f0f0f0f000f000fffffffff0f0f0f0fffffffff0f0f0f0afafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff000f000f000f000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00000000000000
  | 0, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ffffffff00000000eeeeeeee00000000f0f0f000f0f0f000f0f0f000f0f0f000ffffff00ffffff000000000000000000ffff0000ffff00000000ffff0000ffffffff0000ffff0000eeaa0000eeaa0000cccccccccccc0000cccc0000cccc0000ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0
  | 0, 14 => 0xffffffff00000000ffaaffaa00000000ccffccff00ff00ffccffccff00ff00ffffffffffaaaaaaaaaaaaaaaaaaaaaaaacc00cc00c000c000cc00cc00c000c000ffff0000ffff0000ffff0000aaaa0000ffffffffccccccccaaaaaaaa88888888ffffffff00000000ff00ff0000000000ccccccccffffffffccccccccffffffff
  | 0, 15 => 0xcccccccccccccccccccccccc88888888ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ff000000ffff0000ff000000cccccccc00cc00cccccccccc00cc00ccfffffffff0f0f0f0aaaaaaaaa0a0a0a0cccccccc00000000cccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 0 => 0xffffffffffffffffffffffff00000000f3f3f3f3f3f3f3f3b3b3b3b3b3b3b3b3cccccccccccc0000cccccccc0000000033ff33ff33ff33ff33ff33ff33ff33ffffff0000ffffffffffff0000ffffffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffffffffff0f0f0f0ffffffffa0a0a0a0
  | 1, 1 => 0xcccccccccccccccccc00cc00cc00cc00aaaaffff00000000aaaaffff00000000ccccccccc0c00000ccccccccc0c00000ffffffffffffffffffff0000ffff0000cccccccc00000000cccc000000000000ffff0000ffff0000cccc0000cccc0000cccccccccc000000cccccccccc000000ff00ff00ff00ff00ff00ff00aa00aa00
  | 1, 2 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f000f000f000f000f000f000f000f000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffff00ff00ff00ffffff00ff00ff00ffffffff00000000ffff0000000000000000ffffffff00000000ffffffff0000ccffccffccffccffccffccffccffccff
  | 1, 3 => 0xffff00000000ffffffff00000000ffffffffffffffffffffff00ff00ff00ff00fffffffffafafafaaaaaaaaaaaaaaaaa03ff03ff03ff03ff33ff33ff33ff33ffffffff0000000000ffffff0000000000333333333f3f3f3f333333333f3f3f3fcccccccccc00cc00cccccccccc00cc00cccc3333cccc3333cccc3333cccc3333
  | 1, 4 => 0xffff0000000000000000000000000000ffffccccffffccccccccccccccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f033333333000000003333333300000000fc00fc00fc00fc00fc00fc00fc00fc0000000000000000005555555555555555fcf0fcf0fcf0fcf0eca0eca0eca0eca0f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 5 => 0xcccccccccccccccccccc8888cccc8888fffff0f0f0f0f0f0f0f0f0f0f0f0f0f003030303030303031313131313131313fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ff00ff00f000f000ff00ff0000000000aaaaaaaaffffffffaaaaaaaaffffffffffffffffffffffffffff000000000000
  | 1, 6 => 0xcccccccccccccccc0000000000000000cccccccccccccccc3333333333333333ffffccccffffccccffffccccffffcccce0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0000000000f0f0f0fffffffffffffffff
  | 1, 7 => 0xf0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0fffffffff000f0000000000000000000ffffaaaa00000000aaaaaaaa00000000ffffffffffff0000ffffffffffff0000ff00ff00ff00ff0000ff00ff00ff00ffffffffff00000000f0f0f0f000000000ff00ff00ff00ff00cc00cc0000000000ffffffffffffffffcccccccccccccccc
  | 1, 8 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f0000000000000fff0fff000000000fff0fff000000000ffff0000f0f00000ffff0000a0a0000000ffff0000ffff0000ffff0000ffff00ff00fc00ff00fc00cc00cc00cc00cc00cccccccc33333333cccccccc33333333
  | 1, 9 => 0xffffccccffffcccc0000000000000000cccccccccccccccccc88cc88cc88cc88ffffcc00ffffcc00cc00cc00cc00cc0033003300ff00ff0033003300ff00ff00ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffffffff0f00000000000000000f0f0f0a0f0f0f0a0a0a0a0a0a0a0a0a0
  | 1, 10 => 0xff00ff00ff00ff00ee00ee00ee00ee00ccccccccc0c0c0c0cccccccc00000000ffffffffff00ff00aaaaaaaaaa00aa00fffffffffffffffff0f0f0f0f0f0f0f000003333ffffffff00003333ffffffffffffffff0000000000000000ffffffffcccccc0000000000cccccc0000000000ccccccccc000c000ccccccccc000c000
  | 1, 11 => 0xff00ff0fff0fff00ff00ff0fff0fffffffcccc00000000cccccccc00000000ff00000000000000ff00000000000000fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0e0a0e0a0e0a0e0a000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffcccccc00cccccc00cccccc00cccccc00
  | 1, 12 => 0xffccffccffccffccffccffccffccffccffffff00ffffff00ffffff00ffffff00feaafeaafeaafeaaeeaaeeaaeeaaeeaaccccccccccccc0c0ccccccccccccc0c0cccccccc00000000cc00cc0000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffffffff0000ffff0000ccc0ccc0ccc0ccc0cc80cc80cc80cc80
  | 1, 13 => 0xf0f00000f0f00000f0f00000f0f00000afaaafaaafaaafaaafaaafaaafaaafaaafaf0000afaf0000afaf0000afaf0000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000cccc0000ffff000000000000fcfcfcfcfcfcfcfcccccccccccccccccffffccccffff0000cccccccc00000000
  | 1, 14 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000fffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffafafffffafaaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 15 => 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaaffffffffffffffffffaaffaaffaaffaaffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffcccc0000ffff0000cccc0000ffff0000cccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaccccccccccccccccccccccccffffffffffffffff0000f0f0ffffffff0000f0f0
  | 2, 0 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0aaaaffffaaaaaaaaaaaaffffaaaaaaaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000f0000000ffff0000f0000000ffffffffffffffffffffffffaaaaaaaaffffffaaffffffaaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 1 => 0xcccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffffffffffffffffffffffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 2, 2 => 0xffff00ffffff0000ffff00ffffff0000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaa00ffffff00ffffff00ffffff00ffffffffffffcc00000000ffffffcc00000000eeaa0000eeaa0000eeaa0000eeaa0000ccccffffccccffffccccffffccccffff
  | 2, 3 => 0xafafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f00303030303030303333333333333333300000000ffff000000000000ffff0000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000
  | 2, 4 => 0xff000000fffffffffffffffffff0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc000000ffff0000ff000000ffff0000ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 2, 5 => 0x55005500550055555555555555555511551155115511551155115511551155ffffffffeeeeeeeeaaaaaaaaaaaaaaaa00000000ffffffff0000ffffffffffffffccffcc00000000ffccffcc00000000000000000000000000ff00ff00ff00ffccccccccffccffccccccccccffccffccffffffff00000000cccccccc00000000
  | 2, 6 => 0xfffff0f000000000fffff0f00000000000000000ffffffff00000000ffff0000ffffffffffffffffcccccccc00000000fffffcfc00000000fffffcfc000000000000555500005555555555555555555503030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffff
  | 2, 7 => 0xffffffff0000ffffffffffff0000ffffccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000ffccffccffccffcc0000000000000000fffffffff000f000fffffffff000f000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaafcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0f0fffff0000ffff0f0f
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000ffffcccc00000000ffff000000000000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffff00ff00ffffffffff00ff00ff
  | 2, 9 => 0xfffffffff0f00000fffffffff0f000000000000000ff00ffffffffffffffffff00000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ffff0000aaaa0000aaaa0000aaaa000000003333000033330000333300003333ffffffff00000000fffffffffffffffffffffff000000000fffffff000000000
  | 2, 10 => 0xaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc00ff00ffffffffff00ff00ffffffffff3333330033333300333333003333330000000000ffffcccc00000000ffffccccffff000000000000ffff0000ffff000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00
  | 2, 11 => 0xffff0000cc000000ffff0000cc000000ffffccccccccccccffffccccccccccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaeeee0000eeee0000aaaa0000aaaa0000ccffccffccccccccccffccffcccccccc
  | 2, 12 => 0xffffff00ffffff00ffff0000ffff0000afafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00ccccffffccccffff0000ffffccccffff0000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a800000000000000003333333333333333
  | 2, 13 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccc
  | 2, 14 => 0xffffff0000000000ffff000000000000111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f0000ff00ff00ff00ff0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffccccccccccccccccccccccccccccf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccccccffccccccffccccccffccccccff
  | 2, 15 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffffffffff0000000000ff00ff3333333333333333333300003333000000ff00ff00ff00ff00ff00ffffffffffccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00cc00ff00cc00cc00cc00cc00cc00aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 3, 0 => 0xffff0000ffff3333ffff0000ffff333300003333000033333333333333333333ffff0000fffff0f0ffff0000fffff0f033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00ffffffffffffffff0000ffff0000f0f00000ffff0000f0f0
  | 3, 1 => 0xffff0000c0c00000ffff0000c0c00000cccccccccccccccccccc000000000000cc00cc00ff00ff00cc00cc00ff00ff00ffffffffffffffff000000ff000000ffccccccccfcfcfcfcccccccccfcfcfcfcffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff330f0f0f0f000000000f0f0f0f00000000
  | 3, 2 => 0xffffffffffff0000ffff0000ffff0000cc00cc00cc00cc00cc000000cc000000ffffffccffffffcc000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa0000fffffcfcfffffcfcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 3, 3 => 0xccffccccccffccccccffccccccffccccffff000000ff0000ffff000000ff0000ffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffcc00cc00ffffffffcc00cc00ffffffff
  | 3, 4 => 0xffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000f0f0f0f0fffffffff0f0f0f0ffffffffff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00ff00f000ff00f000ff00f000ff00f000
  | 3, 5 => 0xffffffffff00ff00ffffffff0000000000000000000000005555555500000000ff00ff00ff000000ff00ff00ff000000ffffffffffffffffaaaaffffaaaaffffff00ff00000000000000000000000000ffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000ffffffffffffffffcc0000000000ffffcc0000000000
  | 3, 6 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fff0fff0fff0fff0ffa0ffa0ffa0ffa0fffffffffff0fff00000000000000000
  | 3, 7 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fcf0fcf0fcf0fcf0cc00cc00cc00cc00aaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0
  | 3, 8 => 0xff00ff00ff00ff00cc000000cc000000aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffffeeaaeeaaeeaaeeaa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ff00ff0000000000ff00ff00fffffffffffff0f0fffffffffffff0f0cccccccccfcfcfcfcccccccccfcfcfcf
  | 3, 9 => 0x33003300000000003300330000000000ffffffffffffffff00ff00ff00ff00ffffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000ffffff0000000000ffffff00
  | 3, 10 => 0xffffffff00000000ffffcccc00000000ffff0000ffffffffffff0000ffff00000000000000000000ff00ff00ff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0accccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 3, 11 => 0xffccffccffccffccccccccccccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfc0000000000000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccffff0000ffffccccffff0000ffffcccc00000000cccccccc00000000cccccccc
  | 3, 12 => 0xffccccccffccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000ffff0000ffff0000ff000000ff000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffff
  | 3, 13 => 0xffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000fffffffffffffffffafafafafafafafafffff0f0fffff0f0ffffa0a0ffffa0a0ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff00000000000000000000cccc000000000000cccc000000000000
  | 3, 14 => 0xff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffcc00cc00cc00cc00cc00cc000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 3, 15 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0f
  | 4, 0 => 0xffffff00ffffff00ff00ff00ff00ff00fffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffff00003333ffffffff0000333300000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000
  | 4, 1 => 0xffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffabababababababababababababababab
  | 4, 2 => 0xffffff00ffff0000ffffff00ffff0000ffff0000f0f00000ffff000000000000ff00ff00ff00ff00ff00ff00f000f00000ff00ff0000000000ff00ff00000000fefefefefefefefeaaaaaaaaaaaaaaaa33303330333033303330333033303330ccffccffffffffffccffccffffffffffff00ff00ff00ff00f000f000f000f000
  | 4, 3 => 0xffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffffff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff03cccfcccfcccfcccfcccfcccfcccfcccf03ff03ff03ff03ff03ff03ff03ff03ff
  | 4, 4 => 0xcccccc00cc00cc00cccccc00cc00cc00fffffcfcfffffcfc000000000000000033ff33ff0000000033ff33ff00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 4, 5 => 0xfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffccccccccccccccccccccccccffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc00ff00ff00ff00ff33ff33ff33ff33ff
  | 4, 6 => 0x33330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffffffcc00cc00ffffffffcc00cc000f000f000f000f000f000f000f000f00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000
  | 4, 7 => 0xffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0
  | 4, 8 => 0xffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccfffffffffffffffffffffffff0f0f0f0
  | 4, 9 => 0xfff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000033333333333333330000000000000000ffffcc00ffffcc00ffffcc00ffffcc000f0f00000f0f00000f0f00000f0f0000
  | 4, 10 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 4, 11 => 0xffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00
  | 4, 12 => 0xfffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000
  | 4, 13 => 0x30303030303030303030303030303030ffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0701800400c0501000400c02004004
  | 5, 0, 0 => 0xc17008160014030140f07000500c0503c0e00141b0300b06806500c0f018190014030601401800500c17040160554030141401813500c050480600140c02c0604400500c050400600140503c0e0340050300b01c060014030140a01800500c050240600140301408018005
  | 5, 0, 1 => 0x30140f09800502c1a01825001403090100580050140f0180d00140c02c0501000500c0508c0600140c068060880050840503c060014030140608000507c050780600141b00c0503c065030030680600140307414018005
  | 6, 0, 0 => 0xc0505c37058006030360d4140583460cc0b0140f0180060300b05c320580060300b0143107000603005050060c000600c2f05c1405800600c0505c2e0580060141703c290340060b42c05c140582b602c030140f0180060300b05c2a0a400600c170401606400606c0c02c050a006600c0505c1409c00602c0505c0f09c006
  | 6, 0, 1 => 0xc0505c1608000600c050fc0f05800600c0505c140f800600c0505c3d05800600c170501606413602c140181909400606c0c02c050c40660f0050ec1405813600c0505c140e800600c0505c160e013600c170c4160ac3960000c02c1a01800502c050183809400600c17048160640060300b0142301800606c0c01414018226
  | 6, 0, 2 => 0x302d014140180060300503c0608800600c0505c4b0580060304a0141401800602c170a81609400606c03014170401660300b014061240060304805c1411c0061180b1141401800602c05108440582b606c0c02c05050266030030142801800600c0505c1610c00602c2c108140582b600c1703c4105800600c0505c40050006
  | 6, 0, 3 => 0x2c0505c5305000603005050060340060300b1481410400600c0505c0f144006000030140f01800500c180ec140580060300b014140185060141703c4f034006030051381401800600c050504d01800602c0503c4d01800606c030141704816602c050ec1205813607c0b05c4105800602c050501c09400602c4c05c14058006
  | 6, 0, 4 => 0xc1805c160e00060300505c4e17800600c5d05c0f05800603003014140980060300b0140f0980060300b014141705060141703c1616c0060304a05c141680060305905c1416000606c0b0141401825600c5705c0f0580060300b0681401800600c0505c56058006030030143101800600c0505c5505800600c0505c0f150006
  | 6, 0, 5 => 0x300305c3105815600c0505c6905800600c0505c6805800600c0505c1419c00600c050506618800600c051940f058006190030141401800600c0503c6318800600c170504d06400602c1703c4d06400600c0505c0f16000606c0c02c610c416600c6005c140582b617c0505c141600060f0180ec1405800600c0505c4d0e0006
  | 6, 0, 6 => 0xc7105c1405839607c0b0141401800602c051c00609400602c050506f0940060300b014140186c602c051b814018006030481b4140586c600c050500f0180060300b05c1a0a40060300b0144401800600c0505c0f0581360300505c140586b600c050500609400602c0503c060940060300505c6a0c40060300b0b014018006
  | 6, 0, 7 => 0x2c770141401800600c05108140582b602c051080f0582b600c0505c7605800606c03014170504d606c0b0141703c4d6030050a00608800600c0505c0f1d400600c050900f0580060300b0903105800600c1805c7405800606c030601705016602c180ec140581361cc0505c1413400600c051141401800602c0505c0f1c8006
  | 6, 0, 8 => 0xc0505c1205813600c0504016188006200030141401800600c2c05c140582b6030050c40608800606c0305c0f05819602c0505c7f13400600c0505c0f1f80061f4451941405800600c0505c7c05800600c0505c141ec00606c03014171e81660141703c160340060300b1e41705016602c051e01405800602c0505c6e178006
  | 6, 0, 9 => 0xc0505c8505800600c05048161880060300b0140621000620c05050060940062080b014170501660300b204140580060300b01409018006030050502608800600c05050060002b600c4505c1405815600c0505c0f13400602c7705c1416800602c0505c4d08000600c1805c0f0580060300b0140801800607c1707816064006
  | 6, 0, 10 => 0xc0505c0f13c00600c4505c1405850600c0505c100a400600c170582006400600c050501618813602c050a00609400607c0505c8a05800600c170f41606400600c0505c8905800601417040160340060300b220140180060300b0143109800621c0b014140182b60300b0148601800600c3605c0f0580060300b0140a018006
  | 6, 0, 11 => 0xc0505c310581360300b0147001800602c050c406094006014170501603413601417050162440060300b0149001800606c1f014170781660300b0148f01800600c0505c120a4006014170508e0340060300b0504101800600c0505c8d0580060308c014140183460141704816034006014140182209400600c0505c8b058006
  | 6, 0, 12 => 0x300505c6a05000600c1805c140581360841703c160640060300b01499018006030050500e03400606c03014170582060300b068290180060300505c980580060303c0141401800600c0505c0f25c00602c05050260940060300b2589525000624c0305c1005800600c1805c1205800602c920141401800600c0505c140a4136
  | 6, 0, 13 => 0x141703c4d08800626c0b014140180062483605c1405834600c0505c141980060300b0141201800600c0505c0f18c00626c481b41405800600c050fc140582b600c1708c1606400600c050504d18800602c0503c4d18800602c451941405850600c180501618800600c0505c1626800600c0505c740580060300b01410018006
  | 6, 0, 14 => 0x300b014062900060300b0183806400606017050160340060300b0141a0180060300b0141401813600ca305c0f05800600c0505c0f288006030830141401800600c0503c290180060300b01417284006030052801405800627c0505c1405800600c9e05c0f05839600c0505c142741360b40505c141340060300b05c16270006
  | 6, 0, 15 => 0xc052b014058ab600caa05c1405800606c030141708c16600c0505c0f2a400600c171d8160640062a00505c0f058a760300b014a601800600c050d40f05800626c4805c140586c600ca52541405800600c0505c3113400606c210141703c16600c1805c140a400600c1805c31058006014170504d03400600c0f05862064006
  | 6, 1, 0 => 0x300b0c42600039602c2c05c1413400606c030140f05862606c0c02c050183862c0030141705016602c0505c0f1440062480505c141600060300b278140983960300b0501c0640060300b014af01800600c1703c2906400600c171f01606400600c052b80f05800605c0f058190340060300b014062b40060300b0141c0e0006
  | 6, 1, 1 => 0x300b28c1725000606c0505c0f0580d600c0505c1205800606c0c02c170a81660300b01417058b66030b50141e0180060300b060140180060300b014962d00060300b014b305800600c5d05c140580060300b014b20180060300b014b101800600c0505c1005800607c050781618800606c0c02c1401819602c0505c44134006
  | 6, 1, 2 => 0x2f0030141401800607c0505c1e0a40060300b05c14058bb603003014060e000600c052e814058ab602c052e80f058ab600c0505c0f0581560300b05c3105815600c050582018800600c1703cb90580060300b014b8018b760300b0d81401800600c6005c0f05800606c0c02c050501c606c030141703c29600c0505c14238006
  | 6, 1, 3 => 0x1417058200340060300305c2a05800603003014140380060300b1843105800600c0505c0f05850602c0505cc005800603005050bf0880060300b24006064006248050d414058346030030903105800600c0505c14058be602c0505c0f2f400600c0505c0f01800603003050060640060300b03c0606400600c0505c14058136
  | 6, 1, 4 => 0x300b014143206c60300b074140180060300b014a10180060300505caf16000600c0505c0f31c0060300b0a01a018006318053140f0580060300b05c0205800600cc425414058006030c301414018006030170501630800603003014140700060300b0140f0700060300b05cc105800600c0505c2908000600c0505c400c4006
  | 6, 1, 5 => 0xc0508c161880060300b014ce01800600c051b40f05800602c0505c530c40060300b05ccd05839600c0505c1633000602c8805c141340060300505c1e32c00606c0c00c0505006606c0c02c0503c06603073014140180060840503c161880060300b01414058ca600c451941405800600c051080f05800600c0505c14058c96
  | 6, 1, 6 => 0x2c4505c1435400600c45090140580060300b2781401839600c053500f058ab600c0505c7a0580061f44505c140585060840505c0f0a4006014170781634c00602c0505c14058d2600c2c05c0f05800600c0505cd10580060300b0147f01800600c0505cd00580060300505cb216000600c1805c140580060300b05c41058cf6
  | 6, 1, 7 => 0x24cdd05c0f05800600c0505c230a400600cdc2540f0580060300b014db0c400602c17050163680060300b28c14018006030d905c140580060141708c160340060300b014d80180060300b35c1401800600c0505cd60580060307d01414018006030030140f0180060300b014060800060303605c1416000600c0505c0f0586c6
  | 6, 1, 8 => 0x300b16414018006030e1014170501660300b014e001800600c170501637c00600c170401600039600c0503c291880060b405108140582b60300b0c45a01800602c0505c101340060140f0586203400600c1725410058006030140181908800600c0505cde0580060300b0c40600039603005018380880060300b0a006064006
  | 6, 1, 9 => 0x17c0b0141401800600c050ec1405813602c050ec0f0581360300b050260640060300b39c310180060302101414018006030050501c088006030050d4b20583460300b014260e0006030e6120140180060300b05ce50a800600c0505ce405800600c0505ce30580060300b0c406064006030170a81608800600c0505c0f388006
  | 6, 1, 10 => 0xc0505ce8058006
  | 7, 0, 0 => 0xc02c17110160640070000c3b017050163ac0070000c00c6005c140580070000c3a80505c140580070000c014170c4c70880070000b0144505c141340070000c02c05350160e0ab70001b03003014170502970001b0300b0141703c297000870b40505c140582b70000c00c0505ce90580070000305c14058190940070000b05c0f058190940070001b03003014170c41670009b02c0505c140580070000c02c0505c14238007
  | 7, 0, 1 => 0xc02c05050a21880070000c02c0505c143b80070000c00c0503c161880070000c02cd405016064ab70000c01417050630880070000c02c052e814058ab70000c20c0505c140580070000c00c0505c140581570000c02c05058201880070000c02c1703cb90580070000c02c05050ed1880070000007c0505c1e0580060000c02c0505c160e06c70000c02c9e050161883970000311417050160003970000305c1403c16064007
  | 7, 0, 2 => 0xf302c0505c140580070000c02c17050160646c70000c02c0505cce0a4007000032780505c0f0580070000c02cdc254160e00070000b05c90058190940070000c02ca3050161880070000c02c0505c1405813700003014f205c0f0580070001b0300b01417050c770000c02c05360161880070000c02c0505c143c40070000c02c050a029018007000bc0300b014140180070000c3c0053bc0f0580070000c1f40505016188007
  | 7, 0, 3 => 0xc02c0505c143d40070000b05c70058190940070000c02c0505c7f0a40070001f02c0505c160e00070000c02c0505c143d00070000c27817050160883970000c20c0505c142a40070000c00c0505c161240070006402c050ec120580070001b0300b014420501670000c02c0505cb40c40070009302c4505c140580070000c02c0505c162900070004600c4505c140580070004602c4505c0f0580070000c00c0505c940c4007
  | 7, 0, 4 => 0xc01417050163ec0070000c01417360160880070000c00c0505c143e80070000c02c0505cf9058007000f801417050160880070000c02c0505c142f40070000c01417050a20880070000c0b40505c0f0580070000c014140a4060880070000c014160e062088007000030144505c160e00070000b01417050f70940070000c00c0505c140180070000c02c0505c0f0180070000c02c0505c163d80070000c0141705820088007
  | 7, 0, 5 => 0xb500c0505c0f0580070000c02c173fc141040070001b0300b0146d0501670000c05016188190880070000c05c950c4160880070000c02cfe05c141680070000311417050160640070000c02c0505c3118c007000e626c4805c140580070001f02c17050160640070000c02cfd05c140583970000c28c17050160880070000b0840505c0f0580070000b014173f0160940070000c02c31058620003970000c02c0505c14058be7
  | 7, 0, 6 => 0xc40c0505c140580070000c02c9e05c310583970000c05c3105822000397001020300b014140180070008702c05108140582b70000c02c05050a91880070000000c0505c160800060001b19003014170501670006402c050ec14058137000030141703c160003470000c02c0505c144040070000c00c0505c140585070000c02c0505c0f0585070000c02ca305cb80580070000c02c05400140180070000c02c0505ca6058007
  | 7, 0, 7 => 0xb01417050970940070000c02c050a4381880070000c02c0505c1441c0070000c1f40505c310580070000c02c0505c312880070000c02c050c4290180070000c02c0505c290800070000c01417051060c00070000c02c9e05c141f83970000b01417051050940070000c02c0505c400c40070000c01500410160880070000301417050160c00070000c0141703c160340070000c02c9e05c140a43970000301417050160acab7
  | 7, 0, 8 => 0xc02c05050164340070000c014170510c0880070000c31805314140580070000c02ca305c140a40070010b00c0505c140580070001b0300b0b0170501670000c02cc4254140580070000c02ca305c310580070010a01417050160940070000c02c0505cd80a40070000c02d09050164200070000b00c0505c230580070000c02c1735c140a40070000c01435050160880070000c1f40505c140a40070000c00c0505c0f0a4007
  | 7, 0, 9 => 0x11202c0505c140580070001b0300b014171101670000505c1431c22094007000c600c0505c0f0580070000c02c140a4620640070000c02c17254310a40070000c02c17254162100070000c02c0505d110c40070000c02c310586206400700003014172e8140580070000b014172e80f0580070000c014174401643c0070001b00c0505c140582570001b02c0505c0f0582570000c01417050a90880070000c02c1705016438007
  | 7, 0, 10 => 0xc02c45194140580070000c00c05108140580070000c02c051080f0580070000c02c0505c14058c970000c02c170c4290003970000c02c17058840003970000c02c050507e0980070000c398170501644c0070004602c4505c990580070001b0300b014140180070000c014170a4380880070000c39848050161880070000c00c0505c1431c0070000c02c0505c0f31c0070000c2a00505c140583470001b00c0505c1403c167
  | 7, 0, 11 => 0x301417058380002b70008702c2c05c140582b7001160300b014170501670000c05c140a4190880070000c02c050d4140a40070000c02ce70c4161880070000c05c31058190880070000c4540505c140580070000c02c050d4310580070010b21c0b014170501670000c0840505016188007000640143b050160880070000c02c17051140640070000c02c05401040a40070000c02c170c47e0003970000c02c170c4160d0397
  | 7, 0, 12 => 0xb0141703c1646c0070000c00c051b4140580070000c02c051b40f0580070008702c0505c440582b70000c02d1a05c140580070008301417058380940070000b00c0503c161880070000c02c96254140580070001b0300b370950501670011902c0505c140580070011802c0505c140582b70000c02c0505c163300070004602c4505c100580070000c02c0505c312a40070001b02c0505c700582570000c014170501645c007
  | 7, 0, 13 => 0xc02c050511f1880070000c02c5905c140a40070001b03005050161882270001b00c05114170501670000c0151e050164740070000b01417050630940070006400c0505c0f0580070003302c0503c161880070001b07c0b014170501670000305c14058190002b70000c39c170c4160880070000c02c0505c990585070000c01414058620c00070000c02c0505c164700070000c02c170c4291680070000c318053bc14058007
  | 7, 0, 14 => 0xc3984805c310580070000c01417050164880070000b27817050160943970004602c4519414058007001210300b01520050167000030141703c160880070008702c0505c160e02b70000c02c170c4290640070000c02c17058840640070000c02c1805c140580070000c02c050d4b20580070006402c050ec140a4007000033100505c140580070006402c050ec310580070000c02c0508c161880070008305c1405819094007
  | 7, 0, 15 => 0xb01417360160940070008702c17050160642b70000c02c0505cb8058cf70007d01417050160940070000b01417050a20940070000c02c1723c16000397000030141703c16094007000000840505c0f0580060000b014140a4060940070000b014160e062094007000330141703c160880070000b01417058200940070000c3984805c140a40070000c00c2c05c140580070000c02c2c05c0f0580070000c02c1725014064007
  | 7, 1, 0 => 0x5f02c0505c140a40070001b0300b014140a46270000b05016188190940070000b05c950c4160940070001b0300b01431058627001270300b014170501670000c02d26050160640070000c02ce705c310a40070000c02c05050164940070000c0840505c140a40070000c4900505c140580070000c0840505c310580070000c02c17051230583970000b28c17050160940070000c00c0505c440580070000c0141708c16088007
  | 7, 1, 1 => 0xb05c31058250003970006402c180ec140580070000c02c17104160e00070000c02c0505d290580070000c00c0505c140586c70000c02c0505c0f0586c70000b00c0505c0f0a40070000c02c360d4140580070000c2300505c160e03470000c02c05194140585070000505c160e0220940070000301417051280580070000c02c3605c140580070000b0141703c160340070000c00c0535014058ab70000c02c053500f058ab7
  | 7, 1, 2 => 0xc00cdc254140580070000c02cdc2540f0580070001b0300505c140a42270000c014173a4160880070001705016064220940070000b01435050160940070001b0300505c310582270003302c0505c0f0a400700003014171c0160940070000c01417050290c00070000000c0505c23058006000034ac0505c140580070000c014170c4160c00070000b01500410160940070000c02c17050164a83970000c02c1724031058007
  | 7, 1, 3 => 0x30144505c0f0580070000c02c0505c144b40070000c02c0505c1413c0070001f00c0505c140580070001f02c0505c0f0580070000b01417050164b00070000c02c1723c160640070000c02c05058491880070000c24cdd05c14058007000870300b014140180070004602c45050161880070000c02c050501e0180070000c02c0505c230a40070000c02c0505c142740070000c02c05250311880070000c2301705016064347
  | 7, 1, 4 => 0xc02c0505c144bc0070001b20c0505c140582570000b2480505c160e00070000c01417058490880070000b2480505c8b0580070000c02c0505cde0580070000c02c17240160640070004611417050160880070000c01417250310880070001b00c0505c140582b70000b014170a4380940070000c02c05050fa1880070000c0b405050161880070000c0140f058620880070000c02c0505c144b80070007d0144505c14058007
  | 7, 1, 5 => 0x300b014060e00060000c02c0505c143dc0070000c02c17254100580070000c02c0505c144cc0070000c02c171c0160640070000c02c05050161885070000c02c05410164c80070000c01417050060880070000c02c0505ce90a40070008c00c0505c0f0580070000b05c140a4190940070001b0300b014170c42970001b0300b014170588470000b05c31058190940070000c02d3105c310580070000c02c0505d30058007
  | 7, 1, 6 => 0xc02c17040160003970000c00c05050291880070000c02c0503c291880070000c00c050c41618800700003014174d40f0580070000c02c05050580180070000c02c0505cfc0580070000c02c0505c540e00070000c0f00505c160e00070000c01414058620340070000b24817050160640070013402c0505c140580070000000c0503c16188006000e612017050160940070001b0300b014172501470000c01417050fa088007
  | 7, 1, 7 => 0xc0f017050160640070004602c4505c310580070000c01417050160885070013702c0505c0f0580070000c00c0505c143880070009b02c051b4140580070000b39c170c4160940070006400c0505c12058007000000300b050060640060002101417050160940070000c02c170501637c0070000b01417050164d80070000c3c0053bc140a40070000c2d40b05c4105800700003014d405c0f0580070000c3c0053bc31058007
  | 7, 1, 8 => 0xc0b40505c140a40070000c0141703c2908800700083014170501646c0070000c0b40505c310580070000c02c05050c71880070000c1280505c140a40070000c02c0505c31018007000030144805c0f058007000033700505c0f0580070000c02c0505c291240070001b02c05050161882570004602c4505c140a40070000c02c0505d3a0e0007000030153905c140580070000c02c17050540640070000c4e00505c14058007
  | 7, 1, 9 => 0x13f01417050160c0007000000300b05c2a0580060000c02c050ec140581370000c02c0505d3e058007000bc00c0505c230580070001b0300b05c141041670006400c0505c140581370000b0141708c160940070001b01417050160882570000c4f40505c140580070000c4280505c1405800700003014173140f0580070000c02c170c4160013c70000505c14058300940070000c02c17264160640070013b00c0505c14058007
  | 7, 1, 10 => 0xc02c17040160640070000c02c1750c160640070000c02c0505c14508007000030141703c160002b70000c02c0505c145040070000c02c0505c140a45070014000c0505c140580070000c02c0505c1409c0070000301417050230580070000c02c0505c31058507000000141703c160340060000c01417138140a40070000301417050291340070000b0141703c291340070001b0300b0141723c1670000c02c0505ce8058007
  | 7, 1, 11 => 0xc02c0505c580e00070000c02c0505c1452c007000830141703c16094007000000300b014140700060000c01417050290340070000c01417078165280070000c01442050160880070000000c0505c0f0a40060000c02c03014140180070000c014170c4160340070014906c03014170501670014802c0505c140580070000c02c0551c140a4007000035180505c0f0580070000c0154505c140580070000b5100505c14058007
  | 7, 1, 12 => 0x14f00c0505c140580070014e0300b014170501670009b02c0505c140586c70000c02c0505c370580070006400c05050161880070001b0300b01417240167000330300b014140180070000c02c05194160e00070000301417050160014d70000c00c0505c310a40070000c00c0505c162100070000c02c0518c38188007000030144505c100580070000c5300505c140580070000c02c2f05c140580070000c02c0505c2e058007
  | 7, 1, 13 => 0xc20c0505c160e00070000c02c0505c3131c0070000c0146d050160880070000c02c65050160640070008700c0505c140582b70008702c0505c0f0582b70000c02c1418c620640070001b0300b014171c01670000c02c17048160640070000c02c17050580640070001b02c0505c140a42570000b014173a4160940070001b02c0505c310582570000c02c0505ccd0580070000c00c0505c940500070009b02c0505c160e0007
  | 7, 1, 14 => 0xc02c05050061780070000c02c0505c1455c0070000301414058620940070000b0140f058620940070000c02c05108310580070000c01417558160880070004602c17050165540070000c02c0505c165500070000b014170501654c0070001b03152014170501670000c02c17050165440070000c02c2c050161880070000c02d5005c1405800700003014173bc0f0580070009b02c17050160640070001b02c9201417050167
  | 7, 1, 15 => 0xc20c1705016064007000030141403c161880070000c02c0505c145740070000006c0c02c050500660000c5700505c140580070000c02c05110161880070000c02c05050060e00070000c0141756c160880070000c02c050515a1880070000c02c0505c160e0137000f0014ef050160940070000c02c170c4160ac3970000c02c05108140a40070000c02c0505c145640070000c02c0505d5805800700083014171c016094007
  | 7, 2, 0 => 0x2d01417050160940070000505c0f058220940070015e00c0505c0f0580070000c02c17058a40640070000c02c0505c143b40070000c00c050fc140580070000b01417050060940070000c02c0505c140f80070000c02c0505c3d0580070000c02c17050160641370000c0b017050160880070000b01417058490940070001b0300b014170505470001b0303c014170501670000c02c0505c140e80070000b0141725031094007
  | 7, 2, 1 => 0xc00c0505c8f0580070000c01417110160880070000c02c051b4140a40070000c1f40505c140580070006401417050160340070000c00c17050410580070000c02c1703c410580070000c02c051b4310580070001b0300b014172641670000b01417050fa094007000e600c0505c0f0580070000c02c0505c16580b770000c02c05050161886c70000c2300505c0f0583470000c57c0505c310580070000c02c0505c40050007
  | 7, 2, 2 => 0xb01417050160945070000c24c0305c310580070016200c0505c1405800700003014172e00f0580070000c02c0505d1105000700003014172540f0580070000c02c0505c144046c70000c014d405016088ab70000c02c9e014140180070013f0141703c160880070006400c0505c140a40070000c02d0028d040580070000c02c0505c145840070000b01470058620940070000c02ca305c140580070006400c0505c31058007
  | 7, 2, 3 => 0xc02c0505c750e0007000030141703c160003970000c02c17298160640070000c02c170502a0580070000c02c2c05c140a40070000301445050161880070000c02c2c05c310580070000505c140580d0940070000c02c0505c145900070000c00c0505c900580070000c0141758c160880070001f02c05050161880070000c01417050160886c70000c014170501e1600070001b0300b01417040167000030141805c14058007
  | 7, 2, 4 => 0xc02c17050750640070009200c0505c140580070000b2480505c0f0580070000c59c0505c140583470008c2480505c1405834700003014170500f0a40070000c02c0505c440a40070000c02c05051661880070000c37095050160880070000c00c0505c700580070000301417050290940070000b0141703c290940070000505c1403c160340070000c02c0505c1459400700003014170c4160940070000505c7005822094007
  | 7, 2, 5 => 0xb01417050c70940070000c02c180ec140580070006400c1805c140580070001b0300b014650501670000c02c05350140a4ab70000c02c05050060003470000c02c0535031058ab70004600c0505c0f0580070001b0300b0141418c6270000c014170504f0340070000c02c050504d0180070001b0300b014170481670000c02c0505c144300070001f01417050160880070001b0300b014170505870000c2d40b01414018007
  | 7, 2, 6 => 0xc00c0505c141500070000c02c0505c0f1500070000c02c0505d6b0580070001f02c0505cb80580070000c0f00505c0f0580070000c02c0505c140a46c70000c02cd4254310580070000c5a817050165a40070000c02c0505c310586c70000b014175a0160940070000c3984805cd80580070000c00c0505c141440070000b014171b8140a4007000000300301414018006000000300b0140f0180060001b26c0b01417050167
  | 7, 2, 7 => 0x30141703c160640070000c02c175c4310580070000c00c5705c140580070000c02c0505d700580070000c02c170c4160640070000c02cdc254140a40070000c02c052b8140580070000c02cdc254310580070001b03083014170501670000b014170516f0940070000b01417050165b82b70000b014171c0290940070000b014170516d0940070000c02c0505c7e0e00070000c5b00505c140580070000b0144205016094007
  | 7, 2, 8 => 0xc02c0505c145e00070000b5dc0505c140580070000c014170501616c0070001b0300b01417058a470001b0300b05c160e01970001f02c0505c140a40070000c02c0505c145d80070000c02c05050165d40070001f02c0505c310580070000511417050160340070000c02c170c4160017470000c02c170507e0640070000b2a00505c140582b70000c00c0505c990580070000c02c0505c145cc0070000c00c0505d72058007
  | 7, 2, 9 => 0xc02c1805c160e00070000c02c5d05c0f0580070000339c0505c0f0580070000c02c17050165f0007000a800c0505c0f0580070000c00c0505c100580070000c0840505c140580070000c5780505c1e0580070000c02c175ec160640070000c014ef050165e80070000b0146d050160940070000c014140a462088007000030144505c140a40070000c02c0505d790580070000c0143105862088007000030144505c31058007
  | 7, 2, 10 => 0x1810300b05c310580070008301414058620940070000c01417050166000070000c02c055fc140a40070001b0300b0141729816700003014170ec0f0580070000c02c05050260003970000b0b017050160940070000c02c0505c140597e70000c02c172c8160640070000301414058620002b70000c02c172c4160640070000c02c0505c165f40070000b1dc0505c140a40070000c02c0505c4d0e00070000c02cdc254b1058007
  | 7, 2, 11 => 0x640300b014140180070000b01417110160940070000c00c05050631880070000c02c0503c631880070018501417050160940070000c02c050c4291880070000c02c05058841880070300b258170c4160003980000c00c0505c120580070000c02c170504d0640070000c00c0505c141600070000c02c0505c0f1600070000c01417050160c00070000c02c0505c166100070000c02d8305c140580070000c02c0560814058007
  | 7, 2, 12 => 0xc02c0505c1419c0070000c02c3605c160e00070002d01417050160002b70001b0300b01417050757000b507c0505c1e0580070000301414058626200070000c61c0505c140580070009b00c0505c140580070009b02c0505c0f0580070000c02c05250141880070000c02c0505c166180070000c02c0505c1447c0070000c02c05050661880070000c00c05194140580070000c02c051940f0580070000c2d41707816064007
  | 7, 2, 13 => 0xc01417058840880070000b01417050160946c70000c20c0505c0f0580070000c00c0505d8e0580070000b01417634160940070000c02c0505c140598c7000f000c0505c0f0580070008702c05050161882b70000301417050750002b70000b0141762c1609400700003014dd05c0f0580070018a02c0505c140580070000c02c05050060880070000301417050160001370000c02d8905c140580070000b014d405016094ab7
  | 7, 2, 14 => 0x301417050165540070000b37095050160940070000c02c173a42a0580070000c00c17058380640070010202c0505c141340070000c02c050500f0180070000c00c0505c140581370000c02c0505c0f0581370009201417050160003470019103190014170501670000c01417250140880070000c02c05050060940070000c02c172e016064b77000bc00c0505c160e00070000c63c0505c140580070000c014170c429088007
  | 7, 2, 15 => 0x8702c0505c141d42b700003014170c4160002b70000c02c6005c140580070001b0300b014170507e70000b014172a438094007000bc00c17050160640070008701417050160882b70000505c140580d0002b70000c02c3605d960580070000c02c0505c140599570009300c4505c140580070000c02c17240166500070000c00c0505c16290007000461f44505c140580070000c02c0505c1464c0070000c02c0505d92058007
  | 7, 3, 0 => 0xb05c142a4190940070000c02c14104161880070000c02c0505c146700070008301417050290940070000c2d40505c8a0580070000c23005050161883470000c02c0505c1466c00700083014170c4160940070000c02c0505c140581570000c02c17050b90580070000c02c0566814058007000050501618822094007001990300b278170501670000b01417660160940070019700c0505c140580070000301417050290002b7
  | 7, 3, 1 => 0xc1f40505c140585070000c02c0505c161240070000c02da005c310580070000c02c0505d9f0580070000c6780505c140580070000c00c0505ca60580070000c2300505ca60583470000c02ca305c1e058007000330840505c0f0580070000c02c0523c1618800700003014f205c140580070000c02c0505c292100070000c02c0505c1432c0070000c0f00505c120580070000c6740505c140580070000c20c0505c70058007
  | 7, 3, 2 => 0x1990300b05c310580070001b0300b060170501670000c02c0505c141c80070000c02c05114140180070000c0b40505c140580070000c02c05240161880070000c02c7105c140583970000c02da205c140580070000c05c14104160880070000c02c05194990580070008702c0505c140a42b70008702c0505c310582b70001b0300b014172c81670000c02c0551c142880070000c02c05050166840070001b0300b014172c4167
  | 7, 3, 3 => 0xb0143b050166940070000c0f00505c140581370000b014140a4620940070000c02c0505c760580070001b0300b014170504d7001a400c0505c140580070000b01431058620940070000c02c8805c140a40070000c00c0505c141d40070000c02c0505c0f1d40070000c02c0505c143540070000c00c05090140580070000b00c0505c1005800700003015a305c140580070000c0141723c160880070000c02c1805c74058007
  | 7, 3, 4 => 0xc01417051ac088007000030141705016001ab70000c01417240160880070000c2300b014140180070000c02c0505c145945070000c02c0505c14059aa70000c02c0505c140585070000c01417050166a40070000c02c0505cff050007001a802c0505c310580070000b24805050161880070000c69c0505c140580070000c02c05108140582b70000c6980505c140580070001b030b5014170781670000c02c051c016188007
  | 7, 3, 5 => 0xc0f005050161880070001b0300b0d8170501670000c2300505c140a4347000000300b014280180060000c02c17104310580070000c02c0505c141ec00700003015ad05c140580070000c014171c0160880070000c2300505c310583470000c02c0505c970e00070000505c140a4220940070000b00c0505c120580070001b0300b014171e81670000505c31058220940070000b014170501634c0070000c0141705016034007
  | 7, 3, 6 => 0x30141703c16000ab70000c02c0505c166c80070001b2f003014170501670000c02c17050970640070000c0141731c380880070000c02db1014140180070000c02c0505c14059b07001af02c0505c140582b70001b03003014170583870000c02c0505c146b80070009201417050160880070000c02c0505c8f0a40070000c02c05350140180070000c00c0505c141f80070000c02c0505c0f1f80070000c02c17050410a4007
  | 7, 3, 7 => 0xb00c0505c140581370000b01417051b60940070000c05c1431c190880070000c02c170c4166d40070000c02db405c140580070000c02c05050062880070000c02c0505c900a40070000c01417050540880070001b0300305c140581970001b0300b05c0f0581970000c02c05120140180070008300c0505c140580070000003005050060880060000c01417051b30880070000c02cdc014140180070000c02c0526416188007
  | 7, 3, 8 => 0xc02c17050166e00070000c02c0505c120581370000c02c05040161880070000c01417051b70880070000c00c0505cb20580070000c02c0505c700a40070000c02c0505c145b40070000c00c0505cb1058007000800300b014140180070000c2300505cb20583470000b014170c4290940070000b01417058840940070014000c17050160640070000c02c2c05c140582b70000c02c051b4d80580070001b02c0505c142a4257
  | 7, 3, 9 => 0xc01417051bd0880070000c02c0505c146f00070000c02c05050060002b70000c00c0505c141340070000c02c0505c0f1340070001b0300b05c900581970000b01417051bb0940070000c00c1805c140580070000c02c1805c0f058007001ba02c0505c140580070000b2480505c140a40070000c02c1710416000b770000b2480505c310580070000c02c05051b91880070000c01417264160880070000b0141725014094007
  | 7, 3, 10 => 0x9b02c0505016188007001c100c0505c140580070006400c0505c140580070000c02c05048161880070000c02c05050581880070008702c0505c141340070000c01417040160880070000c02c0505dc00580070000c0f00505c140a40070000c02c0505c630e00070000c02c0505c311500070000c0f00505c310580070000c57c0505c14058007001bf00c0505c140580070000c02c0505dbe058007000000300b01431018006
  | 7, 3, 11 => 0xc02c050a4060e00070000c02c2c05c14058007000000300b014140980060000c01417051060880070000b2480505cb20580070000c02c9e05c160e03970000c00c0505cb8058b770000c02c0505c990a40070000c00c3605c140580070000c02c3605c0f0580070000c02c172e041058b770000c02c1705063064007000030141703c160340070011800c0505c140580070000c02c17560160640070000c2303605c14058347
  | 7, 3, 12 => 0xbc00c0505c0f0580070000301417050160940070000b0141703c160940070000000c0505c100580060000c0141418c620880070000b05c14104160940070000c12017050167100070000c02c0505cd80586c70000b014170501670d4d70000c20c05050161880070008c01417050160943470000c01417048160880070000c01417050580880070000c1f40505c160e00070000c02c0505ca20e0007000030141705016708007
  | 7, 3, 13 => 0xc02c140a4060640070000c02c160e0620640070000c02c4505c140585070000c02c0505c100a40070000c02c17058200640070000b01417051c60940070000c02c05050161881370000c02c0505dc50c40070009b01417050160880070000c014170508e0880070000b0141723c160940070000c02c170f4160640070000c02c0505c145680070000c02ca305c160e00070000c01465050160880070000c02c05050ee188007
  | 7, 3, 14 => 0xc01417051c90880070000c398481b4140580070001f00c0505c0f0580070000301417050a90940070000b0141703ca90940070000b01417050167200070000c02c17360160640070000c0f01805c140580070000c02c17051c70580070000c02c050a0140180070001b0300b014170509770013f02c0505c0f0580070000c1f417050160640070000c02c17050a20640070000c00c1703c160640070000c02c05058a4188007
  | 7, 3, 15 => 0xc02c050d4160e00070000c02c0505c311600070000c01417050160881370000c7340b014140180070000c3980b014140180070000b2483605c140580070001b0300505c1431c2270000c02c05730140180070000c02c0505c140586c70000000c0505c120580060000c02c0572c140a40070000c02c05728140a40070000b01417240160940070000c02c0505d8d0580070000c01417050c70c00070000c00c0505c1413c007
  | 7, 4, 0 => 0x9b02c0505c140a4007000030150005c0f0580070000b014171c00f0580070009b02c0505c310580070000c02c0505c14059d070000c02c0505c1673c0070000c02c05194140a40070000c02c170c4164200070000c02c05194310580070000c02c17050167397470000c00c17240160640070000c01417058a40880070000c02c050c4631880070000c02c0505c120a40070000b014171c0160940070000c05c160e019088007
  | 7, 4, 1 => 0x4602c4505c140585070000c20c0505c31058007001810300b754170501670000c02c05050297500070000b0141774c160940070000002c05050060940060000c02c0505d980580070000b014171c0a90940070000c02dd205c140580070000c02c35050160640070001f02c0505c140580070000c02c052e0140180070000c02c05298161880070000c02c0505ca90e00070000c02d00410160640070000c02dd105c14058007
  | 7, 4, 2 => 0x301417050167600070000c01417298160880070000c02c0505c140a41370006402c050ec160e00070000c02c0505c310581370000c02c0505c145980070000c02c0505075188007001d702c0505c140580070000b01417050540940070000c02c05050290700070000c02c17050a90640070003c0141705016094007001d601417050160940070000c02c05050060003970000c20c0505c140a40070000000c0505c14058136
  | 7, 4, 3 => 0x6402c3b050160640070000c02ddb05c140580070001b0300b014177681670000c3984805c160e0007000460300b014140180070000c3984805c140586c70000c02c1805c12058007001d901417050160940070001b0300b014170506370000b01417264160940070000c02c0505c292900070000b00c0505c141340070000c02c170a438064007000030147105c140580070000c02c05050310180070000b00c1805c14058007
  | 7, 4, 4 => 0xc02c050507e1880070000b01417051de0940070009b02c0505cd10580070000c0840505c160e00070000c02c0505cb8059dd70000c00c0505c1425c0070000c02c0505c0f25c0070000c02c050505a018007001af02c4505c140580070000c2300505c1425c3470300b00c170c4160003980000c02c95050167700070000c01417050750880070000c2300505c141600070000c02c0505dcc1780070001b00c0505c0f058007
  | 7, 4, 5 => 0x1b0300b014173601670000c02de405c140583970000b014171c0167600070001b0307d014170501670001b030030141703c1670001b0300b014140a40670001b0300b014160e06270000b78c0505c140580070000c02c0505c147880070000b015e105c140580070000c02c0505c143880070000b01417050167800070000c02c0505c280a40070001b0300b014170582070000b01417040160940070000c02c1777c31058007
  | 7, 4, 6 => 0xc02c0505de70580070000c01417058380c00070000c02c05798140a40070001b0300b050161881970001b0300b05c950c41670000c0b405108140580070000c02c0505c147940070000c02c0505006000b770000c02c0505c144500070000c02c1805c140581370000c08417050160640070000505c140580d0c00070001b0300b28c170501670000c02c05050060640070000c02c0505ca60a40070000c0141703cc7088007
  | 7, 4, 7 => 0x1b0300b05c310583970000c02c052c8161880070000b01465050160940070009b0144805c140580070000c02c052c4161880070000c5780505de80580070000b00c1703c160640070000b0141418c620940070001b0300505c160e02270000b01417048160940070000b01417050580940070000c02c0505c311d40070000c07c0505c1e0580070000c014170507e0880070000301417050166940070000c0144805c14160007
  | 7, 4, 8 => 0xc02c0505c2a0580070000c02c050504d1880070001b03017050160642270001b0300b014350501670000c02c0505c1411c0070000c02c0505caf0a40070000c02c18050161880070003302c1703c160640070000c7b00b014140180070000c05c14058190c00070000c02c0505c14059eb70001b0300b015004101670000c02c057a814058007000030141705016001e970000c02ce701414018007000030141705012058007
  | 7, 4, 9 => 0xc02c17050167c40070000c00c0505c1418c0070000c02c0505c0f18c0070000c02c0505df00580070000c014172c8160880070000c02c05258172500070000c7bc0505c140580070000c014172c4160880070001b0300b01417050a970000c02c0505c146d80070000c02c0505c14059ee70008301417050160940070000c2d405078161880070000c02c17254940c40070000c02c1708c160640070000c02c057b414018007
  | 7, 4, 10 => 0xc02c0505c142741370000c02c0505c146ec0070008301417050a90940070000c014170504d0880070000b01417058a40940070001b0300b014170a43870000c02c0505c14059f470000301417050166200070000b05c160e0190940070000c0601705016088007001f30308c014170501670000c02c2c05df20580070000c02c0505c141980070000b01417050160941370000c02c17250310003970000c02c0505c311f8007
  | 7, 4, 11 => 0xc02c173a4160640070001b0300b05c310581970000c02c9e05c8f0583970000c00c0505c160800070000c59c4805c140580070001b1900b0143b0501670000c02c17050167dc0070000c3c00b014140180070000c02c96254310580070000c02df605c140583970000c00c9e05c140583970000c02c9e05c0f0583970000c02c052e016188b77001f500c0505c140580070000c02c36050161880070000c0b42c05c14058007
  | 7, 4, 12 => 0xc02ca305c0f0580070001b030e6120170501670000301417050160ac3970000c02c05050167e0ab7000bc00c05050161880070000c00c0505cd80580070000c3c0053bc160e00070000c02c05498140580070000c0b40505c440580070000c00c0505c142880070000c1f40505c0f0580070000c02c0505c0f2880070000c00c05050290180070000c02c0503c290180070000c00c05058381880070001b0300b05c140a4197
  | 7, 4, 13 => 0x1a802c0505c140580070000c014172e016088b770000000c0505c14134006000030141703c16000a770000002c0505c0f1340060008700c0505c0f0580070000c0d817050160880070000c7f00b014170501670000c02dfb05c140580070000c02c0505cb20a40070000c02c0505c147e80070004602c4505c160e00070000c02c0505cb10a40070000000c1805c140580060000c02df905c140583970000c00ca305c14058007
  | 7, 4, 14 => 0x1b0300b39c170c41670000b014142a4620940070000c02c0505c060e00070001b03021014170501670000c02c057f8140580070000c02c1805c140a40070000c02c1805c310580070000c3c0ef050160640070016200c0505c0f0580070000c02c05400172500070000b01417298160940070000c02c4805c140586c70000c00c14058620640070000c02c0f058620640070000c02c0505c167f40070000c00c1725431058007
  | 7, 4, 15 => 0x2030300b014178081670000c02c17050410580070000b015a3050168040070000c02c17058490640070000c02c1767c160640070000c67817050160640070020000c0505c140580070000c00c170c4160003970000c2d40505c1e0a40070015e02c0505c0f0580070000c02c17250310640070000c02c0505c147fc0070000c0b40505c160e00070000c02ca525414058007000030141703c161880070000c02c0505c31134007
  | 7, 5, 0 => 0x18106c0c02c170c41670000c02c17050fa0640070000c7340505c141600070000c0b417050160640070000c05c0f058190880070000c02c90058620640070000c00c050d4140580070000c02c050d40f0580070000c02c1748c310583970020502c0505c140580070001b02c030141703c1670000c230050d4140583470000c02c17050060640070000b01417050750940070000c00c05401040580070000b0141703c16810007
  | 7, 5, 1 => 0xb11417050168240070000c02c3605c310580070009300c0505c0f0580070000c24c0b05c310580070000c00c0505c142a40070000c02c0505c0f2a40070000c02c0505c148200070000c02e0705c140583970000c02c0505c148180070000c02c171d8160640070000c2a00505c14058a770001b0cc0b0141703c1670000c02c0505c160e05070001b0300505c140583070000505c142a4220940070014900c0505c14058007
  | 7, 5, 2 => 0xc02c0505c146b00070000c02c17050160645070000c00c0505c290e00070000c02caa05c14058007000bc01417050160340070000c02c2c108140580070001f02c0505c1e0580070000c014170501682c3470000c02c0505c900580070000c02c0505c148280070001b0300b0141708c1670000c02c3605c140583470000c01417058380340070013b02c4505c140580070000c02c0505cb80a4b770000c02c3605c140a4007
  | 7, 5, 3 => 0xb2480505c140580070000c01417050168300070000c00c052b8140580070006400c050ec140580070006402c050ec0f0580070001b02c0505c160e02570000c05c14058190340070000000c1703c160640060000c02c05108440580070000b014170507e0940070000c02c0505c700580070000c02d0005c41058007000bc00c0505c140a4007000bc00c0505c310580070000c05c90058190880070000c02c052b014058ab7
  | 7, 5, 4 => 0xc3984805c0f0580070000c02c0505e110580070000b248050d4140580070000c02c0505cc70e00070000c02c17840310580070000b014170c4a90940070020f0300b014170501670000c01417050168380070000c1f40505c99058007000a800c0505c140582b70000c00c17050290640070000c02c1703c290640070000c5480505c140580070000c02c17050168340070000c00c170c4160640070000c02c171f016064007
  | 7, 5, 5 => 0xc02e1505c140580070000c0f00505c140580070000c7580505c140580070014002c1705016850007000032940505c140580070000c02c05108160e00070001b0300b014173a41670000c02c0505dd30580070000c02c0505c1484c0070001b02c17050160642570000c02c0505c314b80070000c02c0505c141440070000c02c0505c168480070000c02c3605cb20580070000c02c0505c146cc0070000c02c0505c702a4007
  | 7, 5, 6 => 0xc02c0505ca625c0070000c02c42050160640070001b03003014140586270001b0300b0140f0586270000c02c0505e19058007000b00300b014170501670000c02c17240290640070000b014172c8160940070000c02c17050168600070000c00ce705c310580070021700c0505c140580070000b014172c4160940070000c8580505c140580070000c0840505c0f0580070000c02c17050c70640070000c02c0505097188007
  | 7, 5, 7 => 0xc02e1b05c140580070000c01417050970880070000c02c051b4160e0007000b501417078160940070001b1180b114170501670000c02c051b4140586c70001b0300b014172503170000c02e1a05c140580070000b014170504d0940070000b00c0505c160800070000c0141431c620880070000c02c0505c144e80070000b06017050160940070001b030f0014ef0501670000c02c0505d720580070000c02c5705c14058007
  | 7, 5, 8 => 0x1b0300b01417050fa70000b87017050167080070000c02c5d05c140580070000c02c0505d430580070001b0302d014170501670000c1f405194140580070001b0300505c0f0582270000c02c0505dc50500070000c02c0505c147780070001b0300b014170500670003300c0505c0f0580070006400c0505c160e00070000c0141703c160c00070000c02c2c05c440580070000b014170500f1340070001b0300b01417058497
  | 7, 5, 9 => 0xc02c0505c148800070000b014174a4160940070000c02c0505c1441800700003014170501687c0070000c02c2c05c160e00070000b014172e016094b770000b0d817050160940070006400c170501606400700003014ac05c140580070009b02c0505cd80580070000c02c0505c148780070000c24c4805c140580070000c02c0505c168740070000c02c6d05016064007000640f0050ec140580070000c00c0505c23058007
  | 7, 5, 10 => 0xc1cc0505c140a40070000311417254140580070000c02cfe014140180070000c02c17050168a00070001b0300505c140580d70000c00c0505e270580070000006c030141703c1660000c02c0505c1405a2670000c02c0505c168940070000c01417050168922370000c02c0505c3125c0070001b0300b014610501670000c02c0505c14888007000030141705838094007001498840b01417050167
  | 8, 0, 0 => 0xc02c051c417050160020000000c02c0505c16290007000000300b05c160e019001c000000c02c0505c140581370000c3c00b0141705029002000030f002c0505c3105800800000030830141705016001c001180b01417050160940080000c02c0505c140594a002000030030150005c140580080000c02c054001703c160020000300b014171c0140580080000c02c0505c14059c300200002c0505c140c4160940080000c02c1705016188190020000009b02c0505c14058007
  | 8, 0, 1 => 0x4602c0511417050160020000300b014170501682c0080000b39c0505c14058250020000000c02c0505ca60580070000c02c0505c144d41600200006c0c00c0505c140580080001b0300b0141703c160020000300b8a40505c140580080000c2300b014350501600200002c0505c1405825000b780000c014170501608830002000030b502c0505c1e0580080000c02c0505c142281600200002c0505c14058190940080000c02c054c417050160020000300b0141705016850008
  | 8, 0, 2 => 0xc0141705016088002ae0000300b0141705016001e980000c02c0305c140581900200006c0c02c0505c140586280000c02c0505c14058004f20000cc0c02c0505c160e00080000c02c0505c14059a500200002c0505c3b050160940080001b21c0c02c0505c1405a0002f00b00c0505c14058008000000300b0141705075001c0006c0c02c0505c140781680000c02c0301417058380020000322b02c0505c140580080000c02c058a8170501600200080c0c02c0505c14058008
  | 8, 0, 3 => 0x6c0c02c1705016065c000300b05c14058380640080000c02c0505c31058002ae0000300b014178b0140580080000c02c0575417050160020000300b01417050166200080000c02c9e05c14058000e60000300b01417050167700080000006c0c02c0505c160e1c000000c02c0505c141f80070000c02d4601417050160020003c00b01417050160940080000c0151e05c14058220020000300b0150905c140580080000c02c0505c1405a240020000cc0c02c1705016064008
  | 8, 0, 4 => 0xc00c0505c14078160020000322e02c0505c140580080000c02c0505c148b41600200006c0c8840b01417050168000000300b0601705016001c000300b2780505c160e00080000c02c0505c140582b0e60002f00c02c0505016188008000000300b014172c816001c00030e602c0505cd80580080000c02c0505c14059ce0020000000c02c0505cb1058007001f50300b01417050160020000300b0141705029000ab80000c02c0505c14058a40020004840c02c0505c14058008
  | 8, 0, 5 => 0xc02c0505c1405a040020008000c02c0505c14058008000bc0300505c14058220020000315e02c0505c140580080000c5a80505c14058220020000300b27817050160640080000c02c0505ca6050160020000300301417050161880080000c02c058bc17050160020000300b0141703c1618800800000030b50141707816001c000316202c0505c0f0580080000c00c0505c140580029e0000000c02c0505c141340070008703003014170501600200021c0c02c0505c0f058008
  | 8, 0, 6 => 0x30030141705838001c000309300c0505c14058008000460307d014170501600200006c330300b014170501680000c02c0505c160e0000d20000300b0150005016188008001490300b01417050160020000000c02c0505cb8058b77000000300b0d81705016001c00030b502c0505c160e00080000c02c0505c1431c220020000300b3f80505c140a40080001b0300b00c0505c1405a0000300b8c40505c140580080000c02c0505c14058008c20006441b0300b01417050168
  | 8, 0, 7 => 0xc02c058cc17050160020001900c02c050ec140580080000002c0505c142a425001c00030054001705016088008000000300305c1405819001c000000c02c1703c160640070001b0300b6400505c1405a0002f00c02c0505c140a4008000b507c0b01417050160020002f00c02c0505c310580080000c02c1705016064000d20000300b0149605c310580080000c2d40b05c14058190020000300b0142c05c14058008000002f0030141705016001c008c80c02c0505c14058008
  | 8, 0, 8 => 0xc02c05400170c4160020000300b37005254140580080000c02c0505c1405a340020000321702c0505c140580080000c02c0505c140580033e0000000c02c17240160640070000b01417050160951b0020000300b014d4254140580080000c02ca5014170501600200006c0c02c05050161880080000c02c0505c140597a0020000300b0150005cb80580080000c02c0505c14059f800200002c0505c1405825000ab80001b0300b01417050160e200006c0c02c0505d20050168
  | 8, 0, 9 => 0x330300301417050160020000cc0c02c0505c0f058008000640300b01417058380020000300b015e405c140580080000c02c0505c140596e0020008e00c02c0505c140580080000c02c0505c160e2370020000300b8d80505c140580080000c02c7d01417050160020000300b00c0505c0f058008002350300b014170c4160020004080c02c0505c140a40080001b0300b2780505c1405a0000300b01417050160017480001b0300505c14058220020000300b0150005c140a4008
  | 8, 0, 10 => 0x1b0300b01417050160d20000300b01417058380940080001b0300b01417050290020000300b014170501687c0080001b0300b014170c41600200006c0c2d40b014170501680000c02c050501618a3d0020000000c02c0505c1425c0070000c8f00b01417050160020000300b8ec0505c14058008000640300b05c14058190020000300b014ac05c140580080000c02c0505c160e0220020000300b2a00505c140580080023a0300b01417050160020000300b014178e414058008
  | 8, 0, 11 => 0xc02c1705104058190020008fc0c02c0505c140580080000c02c0537417050160020000300b11417050160003980000c02c170500f058190020000300505c14058224740080000c02c1705016064250020000000c01417050c70880070000c02c4505c95050160020000300b8f80505c140580080000006c0c00c0505c14059c000001b0300b0141703c1670000c00c0505c14058380020002f00b01417050160940080000c02c1705016064220020006040c02c0505c14058008
  | 8, 0, 12 => 0x300b0141705063001c000300b015f905c140580080000c02c051141705838002000030e602c4805c14058008000870300b01414058620020000300b05c90050160640080000b0150005c14058250020000300b01414078161880080000c02c9e0141723c160020001180c02c4505c140580080000c0141744014058220020000300b015f605c140580080000c00c9e01417050160020000300b2780505c0f0580080000c02c053c81703c160020009000c02c0505c14058008
  | 8, 0, 13 => 0x300b0141705820001c0006c640300b014170501680000c00c0505c14058000d20000300b0141703c160003480000c0141705016188220020000300b015a005c140580080000c02c4805c14058000e60000000c02c9e05c140583970000c2300b0141705838002000030b500c0505c140580080000c2d40b0141703c160020000300b1141705016064008000870300505c14058220020000300505c14078160880080000c02c2101417050160020000300b0141705016000508
  | 8, 0, 14 => 0xc2300b05c14058190020006640c02c0505c140580080000c02c0505c14059320020000000c02ca305c14058007000000300b0141736016001c0006c0b01417050160940080000c02c0505c14059600020000300b01417050160c00080000c02c1705016066140020000300b0141748c310580080000c02c0505c140582b2ae0000000c1f40505c14058007000000300b01417050a2001c000000c00c0505c0f058007000000300b014140a406001c000000c02c0505838188007
  | 8, 0, 15 => 0xc02c05120170583800200021c0c02c0505c140a4008000000300505c160e022001c000300b3700505c160e00080000c02c0505cba0501600200021c0c02c0505c310580080000c02c0505c140782900200006c0c02c0505c14058258002420300b014170501600200042c0c02c0505c14058008000000300b0501618819001c000000c02c17254310580070000c02c0590417050160020000300b81c0505c140580080000c02c05350170583800200006c0c02c0505c14058228
  | 8, 1, 0 => 0xb0141705016094005360000300b12017050160640080000c02c0505c14104160020000000c05c1405819088007000000300b0143505016001c000300b37017050160640080000c3b00b014170501600200006c0c02c0505c144101680000c90c0b01417050160020000000c02c05401040580070000c02c0505c140a4620020000300b014170c416188008000000300b05c31058000e5c0006c0c02c0505c1403c1680000c02cd405c1405819002000030c600c0505c14058008
  | 8, 1, 1 => 0xc02c0505c140a4580020000300b014170501646c0080000c02c059181705016002000030f002c053bc140580080000c3980b0146d050160020000300b0151e05c140580080000c02c0301414058620020000000c02c0505c290e00070000c9140b01417050160020000300505c14058225a40080000c02c0505c160e0000ae0000300b01414058620024480000c02c0505c14058eb0020000000c02c0505c142a40070000c02c0505c14059c40020001180c02c0505c14058508
  | 8, 1, 2 => 0xc00c0505c14058220020000300b0141703c160880080000c02c0505c160e0a40020000000c3984805c140580070000c02cc401417050160020000000c02c17050290640070001b0300b0144505c1405a0000000c02c170c416064007000640300301417050160020001900c02c0505c0f058008000330300b01414058620020006bc0c02c0505c14058008000001900b0143b05016001c000300b05c14058190002b80000c02d0905c14058190020000300b01417050166d4008
  | 8, 1, 3 => 0xc00c0505c1403c160020000001b0300b014140586270000c02c05050160e0620020000300b01417050160024a80000c9240b014170c4160020000000c02ce705c310580070000c02c0535014058002ae0000300301417050160940080000c02c0505c0f058250020000000c0840505c140580070001b0308c02c0505c1405a0000300b0141405862920008000330300505c14058220020000300b01417052470580080000c02c0505cef058380020000300b0b40505c14058008
  | 8, 1, 4 => 0xc3980b01417050161b20000000c01417050160c00070000c02c03014170c41600200002c0505c14058620940080000c02c17254140c4160020000300b01417051280580080001b0300b014170520205a0000300b01417050160340080001b0300b014d405c1405a0000000b00c0505c0f0580070000c00c0505c144101600200021c0b01417050160940080000c02c17050167381900200002c0505c14078160940080000c02c0505c14058001b20000300b05cef05016064008
  | 8, 1, 5 => 0xc02c0505c70058250020001900c0f00505c140580080000c02c1705031058000e60000cc0c02c0505c31058008000000300b0141708c16001c000300b4ac0505c140580080001b0300b0144805c1405a0000300b5a80505c140580080000006c0c0141705016089c000300b0149605c140580080001b0300b3700505c1405a0000300505c14058380880080020306c0c02c0505c1405a0000003302c0505c0f0580070000c02c030141705029002000030e602c0505c160e0008
  | 8, 1, 6 => 0xc02c0505c160e0000e6000030030144505c140580080000c02c051141703c160020000300505c140582243c0080000002c0505c160e025001c000301f02c0505c140580080000c02d0028c170501600200002e1c01417050160940080000c02c0505cb8058380020000300301417051e80580080000c02c0505c95058380020000300b0164c05c140580080000c3980b05c14058190020000300b0141792c140580080000c02c9e01414058620020000cc0c02c0505c140a4008
  | 8, 1, 7 => 0xc2300b0141703c160020000324e02c0505c14058008000460300b0141705838002000030b502c05050161880080000c02c1705016064000e60000300b9340505c140580080000006c0c02c0505c140a5c000000c02c0505ce90580070000c02c0505c140a4380020000000b05c14058190940070000006c0c02c0505c31059c000309e01417050160880080000c02c0505c140a45e00200006c0c02c0505c140582b80000c02c172e014058190020000300b05c9505016064008
  | 8, 1, 8 => 0x300b0141725031001c000300b93c0505c14058008000460300b05c14058190020000300b01417298160003480012106c0c02c0505c1405a0000300b014174d40f0580080006402c0301417050160020000000c3c0053bc1405800700000030030141405862001c000000c02c0503c161880070001b0300b015d505c1405a0008d40c02c0505c140580080000c02c1705031058190020000300b01414058620003480000c02cfd01417050160020000308c00c0505c14058008
  | 8, 1, 9 => 0xc00cdc01417050160020000300b3700505c0f058008000000300b0141705006001c000300b0153905c140580080000c02c0505c160e0190020000300505c14058220003480000c02c9e01417050290020000313702c0505c140580080000c02c9e014170c416002000030b50141705016088008000640300b01417048160020000000c02c0505c161240070001b0300b014173bc1405a0000004602c4505c140580070000c00c0535017050160020000300b014d405c0f058008
  | 8, 1, 10 => 0xc9400b01417050160020000cc0b01417050160940080000c02c1705016064005d200002c03014170500f0580080000c59c0b01417050160020002300b2480505c140580080300b00c0505c14058000e64004ec0c02c0505c140580080000c02c0505c1405a0900200002c0301417050160940080000c2d40b014172e0160020000000c02c0505c143e80070000c00c0512017050160020000300b0144805c0f058008000000302d0141705016001c000000c0141703c16088007
  | 8, 1, 11 => 0xc02c0505c0f058000ae0005000c02c0505c140580080000c02c0505c31058000d20000000c01417050160340070000c02c0505c140a44d0020000000000c0505c0f0580060000c2d40b0141705029002000030b502c0505c31058008000bc0300b0141708c160020001900c02c0505c140581380001b030e602c0505c1405a0000000c02c0505c140585070000c02c0505ddf050160020000300b39c0505c160e00080000c02c1705016064002de000030030141731414058008
  | 8, 1, 12 => 0xc02c0505c140580053600021c0b01417050160002b80000c02c05114170401600200006c0c02c0505cb80501680001b0300b014172541405a00003083014170501609400800000030030141705029001c000000c02c0505c0f0a40070014906c0c02c0505c1405a0009440c02c0505c140580080000c02c0505c3b058380020000000c00c0505c310580070000c02d460141703c160020000300b39c17050160640080000c02c0505c140a4000d20000300301417050160002b8
  | 8, 1, 13 => 0x1b0300b014170503105a00002c0505c1405825804008000870300b01417050160ae0000300b01414058620880080000c3c00b014170583800200002c030144505c140580080000c01417050160880088e0000000c02c0505c1431c0070001b0300b01417050160e60000300b05c3b050160640080014f0300b01417050160020000300b0165305c14058008000640300b01414058620020000001b02c0505c140582570000c02e52014170501600200002c0505c1405838094008
  | 8, 1, 14 => 0x300b0146d05016001c000300b01417440140580080000c9580b01417050160020000308c01417050160003480000b2780505c14058250020000300b0141403c161880080000c3c00b05c14058190020000300b9540505c140580080000c02c05050161882500200006c460300b01417050168000640300505c140582200200003003014173bc140580080000c02c0505cef03c160020000300b0141705016002548000000300b0144205016001c000300b014173a414058008
  | 8, 1, 15 => 0xc02c0505c140580029e0000300505c14410160880080013f0300505c14058220020001900c02c0505c140a4008000640300b014170c41600200006c0c02c0505c14058b780000c014170500f0582200200002c0568c17050160940080000c398030141705016002000030e602c0505c0f05800800000190030141705016001c0006c0c02c0505c140581980000c0141705016088250020000315e00c0505c140580080000c02c0505c1448c160020000300b0141705016124008
  | 8, 2, 0 => 0xc0505c1405825001c000000b0141703c160940070001b0300b39c0505c1405a0000300b01417050290880080000c02c0505c31058220020000300b01417050164a80080000b0141705016094000d20000000c02c2c05c140580070000c02c0506017050160020000316202c0505c140580080000c00c0505cb8050160020000300b014172e00f0580080000c02c172e014104160020000300301417254140580080000c02c0505c9503c160020002d40b0141705016094008
  | 8, 2, 1 => 0xc02e1c014170501600200002c0301417050160002b80018106c0c02c0505c1405a0000300b2480505c14058008000000300b014d4050162adc000300b014170500f0a40080001b0300b014170ec1405a0000300301417050310580080000c02c0505c140a4250020000300b014170c4160940080000000c0505c1403c16001c000000c02c0505c440580070000c00c0505c14058000e60000300b0141703c160003980000c02c0595c17050160020000300b0144505016188008
  | 8, 2, 2 => 0xc02c05350140586200200006c0c3c00b01417050168000000300b3709505016001c000300b9600505c140580080000002c0505c7005825001c0020c0b0141705016094008000640300b06017050160020000300511417050160880080000c02c050d817050160020000000c02c0505c140586c70000c24c0b01417050160020000300b01417051040a4008000460300301417050160020001180c02c0505c0f0580080000c2300b01414058620020000300b0150005c1e058008
  | 8, 2, 3 => 0xc02c05114170c4160020000300b014170501644c0080000c02c0505c1405969002000030030141705016000b780000c02c0512014058620020000300b014178401405800800000030050501618822001c000300b37005050161880080000000c051141705016001c000300301417050160640080000c02c0505c0f058190020000300b0141705838000ab80000007c0b0141705016001c00030ec02c17050160640080000c2300505c14058220020000325902c0505c14058008
  | 8, 2, 4 => 0xc02c0505c1425c000d20000308c02c0505c310580080000c02c0505c14058009120000300512017050160880080000c3700505c14058220020000300339c0505c140580080000c02ce70141703c16002000030a800c0505c140580080000c02c0505c90058190020001900b01417050160940080000c9240b01417050160020000300b05c1405819000ab80000c014d405c14058220020000322102c0505c140580080000c02c0511417050290020000300b05c14058193ac008
  | 8, 2, 5 => 0xb014170500f058250020000300b014d405c140a40080000c02c05350170c4160020001180c02c0505c990580080000c02c0505c160e00092a0009680c02c0505c14058008000000300b014140a462001c0003003014170ec140580080000b0141705016095c20020000300b014170ec0f058008000000300b0143105862001c000308c02c0505c140583480000c02c0505016188000ae0006440c02c0505c140580080000c2300b014170502900200002c0505c1405822094008
  | 8, 2, 6 => 0xc3c00b0141703c160020000300b01417050750002b80000c00c0537417050160020000300b0144805c31058008000000300505c140a422001c000300b0141796c140580080000c02cdc01417050290020000300b0141705016000138000000300505c3105822001c000300b3700505c310580080000b0141705104058250020000300505c14058220002b80000c02c0505016189880020000309b02c0505c140580080000c0141705016890220020003989b02c0505c14058008
  | 8, 2, 7 => 0x20c0505c1405825001c000300b014170c4160002b80000c014173bc14058220020002f00c02c17050160640080000000c0505c14058000adc0002c0505c70050160940080000c02c0505c140595500200002c0505c14059c3094008000bc0300b01417058380020000300b01417050169200080000c02c0505c140a4a20020000300b9700505c140580080000c2300b014172c8160020000300b6400505c140580080000c02c051201705029002000030f000c0505c14058008
  | 8, 2, 8 => 0x870302d01417050160020000300b0141705016001dd80000c02c053c817050160020000308c02c3605c14058008000000300b0141725014001c00030e602c05050161880080001b0300b01417050162ae0007cc0c02c0505c14058008000000300b014170c429001c000000c02c0505c162100070000b0144505c14058250020001180c02c05194140580080000c02cdc014172c4160020000300b0f00505c140580080000c65c0b01417050160020000300b01417050290002b8
  | 8, 2, 9 => 0x1a40300b01417050160020000300b015a305c140580080000c02c0505016188000e60000300b014173bc140a40080000c02d0005c14058190020000300b014173bc310580080000002c050501618825001c00030e601417050160880080000c02c1705016065080020000300b014b8050161880080008c02c0505c14058250020009740c02c0505c140580080000021c0b01417050160adc000300b0150005c160e00080003303021014170501600200002c0505c1405825760008
  | 8, 2, 10 => 0x1b0300b01417058380020000300505c1405822000398000000300b05c1410416001c000300b0141705016001ab8000000308c01417050160d1c0002c051201705016094008000460300b01414058620020000300b97c0505c1405800800000014170501608825001c0002cdc01417050160940080000c02c0505e5e050160020000300505cb8050160880080000c0141725414058220020000300b014140c4161880080000b014d405c14058250020000300b05c1405819650008
  | 8, 2, 11 => 0xc02c0505c140580098600006cbc0300b01417050168000870300b01442050160020001180c01417050160880080000c02c050501618a340020000300b01417050160026080001b0300b05c14058190020000300b014a305c140580080000c014170503105822002000031cd02c0505c140a40080000c3980b01417050290020000300b015ad05c140580080000c02c0505dcc05029002000030e602c0505c31058008000000300b0141723c16001c000300b2780505c14058398
  | 8, 2, 12 => 0x300b014171c016001c000000b01417050290940070000002c0505c3105825001c000300b0166205c140580080000c02c0505016188002de0000308302c0505c140580080000b0141705016094000ae0000300b014172e0140a40080000c3180b01417050160020000300b01417254140a40080000c02c0505cb80c4160020000000c02c0505c900580070000c00c0505c14058002ae0000300b0141703c16000ab80000c02c0505016188190020000300b0141725431058008
  | 8, 2, 13 => 0x303c0141705016001c000300b0141705016002238000460300b01417050290020001180c02c0505c31058008000000000c02c05050060018000300505c1405822000b780000c02ce701414058620020000300b01417050310a40080000c0141705016064220020000000b2480505c140580070000c02c0505c141f8000e60000300b98c0505c140580080000c02c0505c14058340e60005000c02c17050160640080000c02c0505c140a4000e60000300b014170c416000398
  | 8, 2, 14 => 0xc00c0505c140580d0020000300b0141705029064008001180300b01417050160020000300b014170c416064008001c10300b01417050160020000000c02c0505c99058007000870300b0b01705016002000030e701417050160880080000c02c0505cb8058002de0000300b01417050291680080000c02c0505c1405a370020006fc0c02c0505c140580080000b014173bc140582500200006c0c02c0540017050168000000300b0141705054001c000300b9900505c14058008
  | 8, 2, 15 => 0xc02ce7014170502900200021c0c02c0505c160e00080000c02ce7014170c4160020000300b0166605c14058008000bc0300301417050160020002f00c02c0505c0f058008000000300b0141704016001c003980b01417050160940080000c02c0505c14059c20020000300b0141705029000b780000c398051201705016002000030f002c05050161880080000c9940b01417050160020000300505c3b050160880080000c02c0505c160e04900200021c0c02c0505c44058008
  | 8, 3, 0 => 0xc02c0505c3b0c4160020000000c02c0505c12058007000870300b05c14058190020000000c02c0505c141600070000c02c0505c160e2690020000300b05c14078160640080000c02c057b417050290020009a00c02c0505c140580080000c02c0505c140a4060020000300b01417058381880080000c02c0505c142a42500200002c0505cb8050160940080000c3c00505c14058220020000326702c0505c140580080000b0141725414058250020004fc0c02c0505c14058008
  | 8, 3, 1 => 0x300b0141724014058008000000300b0146505016001c000300b014170ec140a40080000b0141705016094000e60000000c02c0505063188007
  | 9, 0, 0 => 0x300b01417050160003980000b01417050160940070300b014172e0140580080300b0141725414058008030e602c0505c140580080300b014173bc140580080000c02c0505c140a40070000c02c0505c310580070300b01417050160002b80300b0144805c140580080000c01417050160880070300b3700505c140580080300b014d405c140580080000c02c05050161880070308c02c0505c140580080300b0144505c14058008
  | 9, 0, 1 => 0xc02c17050160640070000c02c0505c160e00070300b014170501618800821c0c02c0505c140580080300b014170501e05800806c0c02c0505c140580080300b0150005c140580082f00c02c0505c140580080300b0141705016000ab8030f002c0505c140580080300b014170ec140580080300b39c0505c140580080300b0141705016000b780300b01417050160640081180c02c0505c140580080300b0141705031058008
  | 9, 0, 2 => 0x300b01417051040580080300b014170500f0580080300b01417050160940080300b01417050160880081900c02c0505c140580080000c00c0505c140580070000c02c0505c0f0580070300b0141705016000348030b502c0505c140580080300b2780505c140580080001b0300b014170501670300b01417050160e00080cc0c02c0505c140580080300b00c0505c14058008
  | 10, 0, 0 => 0xc02c0505c14058007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fbccc1407f8001fe00780000330798ebf0003fc003f0ff0007ff3fe781fe0007f801e00000fdfe63a0000000000003ffffe0000000000000000000000003c7800000cc00033000a00000660f31d7fffffffffffe000000000000
  | 0, 1 => 0x3c3c00000000039f1e3e000007f8001fe007800003f87fcffffffffffffff000007fffffffffff80000001ffffffff800000000fffff003ffffe000ffe007ff801fe0078073e3f7f98e80f0f003c000c00e7c78fb01401ffe0000000001cf8fdf8000
  | 0, 2 => 0x3fc000ff003f83e01fc3fe7fc666599995950e039b3679aebf0003fc003f000000000000001e1e7878679801cf8f1f78ecfffff00ff003c0000000000000787801e00060073e3c7de0b3ffffc3fffc3ffffff810c098800000000000000000f1e0000
  | 0, 3 => 0x3c3c00000003fffffe3e000000001e1e18000073e0001e383f00000000000ff0007ff33057e01fff807fe1fffff33e19c50000000000003fffffffffffe00001e0001e0000003f79fb380fffc03ffc0f00fff800c0187e00000000001fe000ffe7f0f
  | 0, 4 => 0xffffffff8fe3264cfffe06600019800500000330798e800003fffffff000000003fff8000000000001c1f00fe07f0f03c3cf0f0c000039f1e3ef1c1ffffe00001ff800003ffe003c00003c3c3000fffff8003c707e1e1fffffffffe3070e0ffff
  | 0, 5 => 0xfc000ff000003fc001ffcff9e07ff800000000073e3c7c000000003ffffc00fffff80000007e0007f8007e1fe000ffe0000fffff0000000000000000000000001e0001e0000003c79e333ffffffffffff1c07366cf35d01ffe787fe79e01cf8fdffefe
  | 0, 6 => 0x3ffc00ff003c039f1e3e0001f8001fe001f87f8000001ff000ff0003fc00fe0f800003f98000007ffff800000000000000ffffff0f0cf33fffffffff1d800787e01e7e1800c1fc7be37000003c0003c00000078f3c667ffff8000000000000fff8000
  | 0, 7 => 0x3fc000ff003f83e000000001fffffffffe000e039b3679ac00fffc000000000ffff8fc00000000007f8001fffff0007f3003fc00000000383e01fc30001fe66400000000e039b3660003f0003fc003f00000000000007e1e187879867fe3070e08713
  | 0, 8 => 0xfc000ffffffc0701cd9b0cd75ffffffe001f87ffffffffff3ff00000000000ff0007ff000001e1e7878679801cf8f1f0000fc3c30f0f3ffffc60e1c10e3e07f8001fe007f07c03f860003f0003fc003f00000078f3c667199900000000380e6fdf8000
  | 0, 9 => 0xffffffffffffc701cdffffffe00001ffffe000e73f8001fbc3ffffc00000001c07366cc0007e000007ff81ffe000ffe003003c000000000003801e3e000000001ffffe007f8398001ffc3f00003c00030ff0000700381800007f800001fe0000007fc0
  | 0, 10 => 0xfc000ff000fc3fc001ffcff9e00001e1e18000073e3c79e38000003c0000000000078f3c6071ff9667fd65e380e6cd9e6bafffff00000000701cdfbf0000066000198005000003f07f8f80000000000001c07300000007ffffff8007e0000000000000
  | 0, 11 => 0xfffff00000003fffff9b3000007879e1e19e600038306582a0000000000000e00007ff3f8781fe00066001400000cc1e63afffff0f0f3ffc00001fff0e3ff8001fe001f80e00033619a2bf0003fc003f0ff00066c3fe5000007ffff800380e600066b0
  | 0, 12 => 0xe3f3e00000000701cd9b30001fe67e00000000f83ff37e00000ff000000000e0f807f0ff87fffff807f801fffffffffff3fff33fffccffe87c1ff9bfcdf5f807ffe01ff80f83fc0780300000000000000e0f807f0ff9ffe0007f8007e1fe0000000000
  | 0, 13 => 0x3fc000ff003c00001983fe7fffffe00000000e73fbf7e00000000003fc000e0f807f03f9ffe0007fffffe000000000000000000fffff00000001fff001e00001ffffe000e0398001fbc00f0f3c3c300000e7c0003c7001e000078001801c00f1f782c
  | 0, 14 => 0xfffff00000003fc1cdfff000007ffe01ffe07807fffc7e00c3fffff3332b2a1c07366cf35d000000000000000000f1e780c00000fffff003ffffe000cd61fffffe1e19e60e039b36782a3ffffc0000000ff0007ff000001e1e7ffffffe01cf8f1f7fff
  | 0, 15 => 0x3c3cf0f0cf30039f1e3ec151fe665ff995fd0e039b3679ae800003fc00000fffff8003fe001e1e0078601801cf8f1f0020fffff00ff003c701cd9b3cc740787800000000073e3c7de3b00fffc03ffc0fff0007ff3fe781fe07f807fe1c1f00fe180c0
  | 1, 0 => 0xfffffffffffffffffffff0001fff861ffe61fff8c1f3879cec0f0f3c3c300000e7c78f80007ffff87fff87ffffff0e1873300000ffffffffffffe000fffe00001fffffffffffffffe0000000fc0003c00e007fff03f87fffff807f801fffffffffe63a
  | 1, 1 => 0x3c3cf0f0cf3000001e3cf199ffffe00000000e039bffe00000f0f003c000000e7c78fbc107fffffffffffffffff0007ff003c3c00000000039f0000000000001ffffe000073e0001e3800f0f3c00000000e7c78fbc607e0007f8007e1fe000ffe668a
  | 1, 2 => 0xe3332fffffca8701cd9b3cd7407f81e1fe1e7f07c03ffffffc000000000000e00007f03f87f19997e6657d4380e6fdffefefc000ff000fc3fffffffcff9fffffe00000007ffffc0000003fffffffffc00000007fffff801ffff87fff9e01ffff1ff8fc
  | 1, 3 => 0xfffffffe000001fffffffffffffff8003ff9ff3ffffff33feb2f1c07366cf35d7ffff87fff87ffffff0e18733fc00000000003fffffffc0001f8787fe1fff9ff8c1c3821f4c0f0f3c0003c000e7c78fbc667e1e1f878606601cf80e0f8e3
  | 1, 4 => 0x7879fffffe60073e3c7de3b3fff0003fc00ffff807ffff9ffe1e180000001fe3070e0800000000f0000f0380001ffcff9e00000000000071fc64c9865140ff03c3fc3cf000007efff7f7e01f807f87e1c1f0001e7f30
  | 1, 5 => 0x3c3cf0f0cf30039f1832f1d007f8001fe007f07c03f87fcfff000c3c00c30ff1838100080fffff807f801fc1f00fe1ff3f03fc000ff003c000000000001f800000000007f8003ff800038cccbfffffff1c07366cffffffffffffffffffffff0000000
  | 1, 6 => 0x3c3cf0f0cf3000000000000007879e1e19e67f8c1c3821c4c0f0f3fffffccffffff8fbffe019800066001400000fc1fe3effc030ff030f07f80fe02f05807879e1e19e60073e0001e3800f003c3c03cc00e0078fbc76000007f807fe1ffffffffffff
  | 1, 7 => 0x3fc000ff003c00001fc3cc7fffffe000000000000000000038ccc800000001c07366cc0007fffffffff801fffffffffff0fc000ff000fc003ffe0030061ffffe0000000707c03f860003f0003fc003f00000078f00007fffffffffffe01cf8f1f78ec
  | 1, 8 => 0xfffffccccaffc701cdfffcd7e07f8001fe007fffffff87fcfc000000000000e0f8000000007ffe000000001fff00fff80000000000ff0003ffffe000cc61f800001ffff8007fffff800fc00003fc003c00000078f3c6601e1e0787986601cf8f1f0713
  | 1, 9 => 0x3c3cffffff3000000000000007879e1e19e6000383c7de3b000003fffffc00000078f3c667e0007f8007e1fe0000e07fcf03c3cffffff30701cd832cd7007f8001fe0078f83fc0780303fffffffffc0f00000000000001980007f801400000cc1e63a
  | 1, 10 => 0xfc000ff000fc070001fbcfd9c0787801e00060073e3c7c0003ffffffc003f01c07366cf3457ffffffffffffc1f00fe1ff3ffc3c3fffffffc000001c1ffffffffe0000000000000001fffc00000000000000e7c78f000001e1e0000000001cf8f1f780c
  | 1, 11 => 0x3ffffffffffc03ffe00301e00787800000000073e3c7c0000000000000000ff00000000007ffe07fff87fffff00fffffff03fc000ff003c00001f83fc7c07ffffe001f8007ffc007ff3c0fffffc0000fff000000ffe0000007878678001cf8f1e78ec
  | 1, 12 => 0xffc3cfff0cff3ff9f1ffeffdff8001ffffff87fffffff9ffff8cccbf332bea1c0737efff7f01e1e7878601801cf8f1f78ec03c3c0000000000001e3c0001c666599995950e039b3679aebffffc00003fffffff8003ff801e007878079800000f1f78ec
  | 1, 13 => 0xff000383e00000fe61fe665ff995fd0f839b37f9be800003ff33c001f07f800337801ffffffff81ffffff001fff00000000fff00003ffe000006000001e1e18007ffffc00000000fff3c3ff3cf00e7c78fbc7601e1e7ffff80001cf8f1f0000
  | 1, 14 => 0xe3332ffccafe8701cd9b3fffff87861e1e6007f8c1c3821c43fffcbfffebff1c07366cf35d719997fe67ff4380e6cd9e6fafffff00000003ffffffff001e07ff801fe007f07fe3ffffcff8ffcbfffff2f1c07366cf35d01fe07ffff81fffffffe1ffff
  | 1, 15 => 0xff332ffccafe8701cdfbffdfdffffffffffffff839bfffffffffffffc003f0ff0007ff3fe781e1e7fffff9801cf8f1f7ffcfffff00000f3000001fff0019c7e7df9f9df70e039b3679ae80f0f3c3c33cc00e7c78fbffffffff8000001fffffffff800f
  | 2, 0 => 0xfffc0ffff0ffc700019b3cd75fffff99995950e039bfff9ae80cc0003fc00f00000660ff9f81e000078001801c00f01782c0000000000003ffffe000fe01fffffffffffffffffffff9aebfcccbffffffa1c07366cf35d01ffe787fe79fc1ff8fffffff
  | 2, 1 => 0x3c3c00000f3000001e3e001807ffe01ffe07807fffffe00fff00fffc03ff01f07f80f00007f999666657f4380e6fffe6bf00000fffffffffffffffffffe00001ffffff87ffffc001fffc0fffc03ffc0fe0fffff0ff9f81fe0007f801e01f000018030
  | 2, 2 => 0xfffff00fffffc00001fff007e0000000000007fffffffffcfc00003ffffc0ffffff8003ff871fffe67ffe5e380e6cd9e6bafffff00fffffc03ffffff007fff87800000007fffffffc000000003f3328001c0730003f787fffff87867fe01cf8ffff8ef
  | 2, 3 => 0xe3332ffccfca87c1ff9b3cdf5ffffe01fe1fff07c03ffffcfc0ff00000000f000007f0c007fe00187801861fe3070e0871300000fffff00000000000ffe1f8001fe001f87f8003c79ff33ffffc0000000ffffffff00007ffff807f801fffffffff8000
  | 2, 4 => 0x3fff0000003ffffffffffffe07ffe01ffe07f07c03f87fcfff00fffc03ff01f07f8000060000007ffff801fff000007ff0ffffffffffffc00001e3cf199ffffe00001f8000003ffe003c0ff0003fc00fffffffffffff8000000000001c1f00fe1ff3f
  | 2, 5 => 0xccd003350178fe3264c328a3999a0666a0af1fc640800407ffffff3f3bee1c07366cf35d000007ffffffe00000fffffffffc3c00000003ff9f1ffe0000000000000000007ffc00600c00f0f3ffc33fc00e7c78fbff7fffff8000000001cf8f1f0000
  | 2, 6 => 0x3fc000000003ffffffc3000000001fffffff800000001ffc3ffffffffffff00e7c78f800001ffe00000001ffffffff80001cccd000003578fe3264c328bf80061e006180f801c00000000f0f3c3c33cce0e7c7ffbff781e1e7878679801cf8ffff8ef
  | 2, 7 => 0xfffff00000fffffffffff001e07879e1fffe78073e3c7de3f000003fffc000fffff8003ff87fe1e7ff867f8000000000000fffff00000003fffffffffe1ffe7e79f9f79d8e039b3679ae80fff00000000e0ffc7ffc000000007fffffe1fffff0007ff0
  | 2, 8 => 0x3fc000ff003f8fe33fcffeffff879fe001f87ff3e3ffdff3c00003ffffc00e0ffc0003ff801e1e00000001fffff000000003ffff0ffff3c039f1e3ef1d8000006666a6af1fc64c986517ffcfbfff3bfe1c07366cf35d7ffff807ff81fffffffff8030
  | 2, 9 => 0xfffff00ff0003fffffffffe600000001ffe07ffffffffffffc00003fffffff000000000000000007ffff801fffff0007f3000000cccca000701cc000cd61f87860000019800000382000fffffc0000000fffffffffffffffe000000001ffffffff8000
  | 2, 10 => 0xff33fccccafe8701cd9bfcd740787800001e60073e3c7c00300fffffffffff00fff800fffffe00007879861fe3070e0071300000ffffff3000000000fff80000000000007ffffc001ffc00fff003ff00f00ffc000c0187e00078000781fe000ffe7fcf
  | 2, 11 => 0xf0000003ffffe000f18007879e1e19e67fffffc7de3b38cccb3f3ef3b1c07366cf3dd800007ffff801fffff00078e003ffcf0f0cf3c039f1ffff1dffe67fff99ffd0e039b3679ae800003f3f38001c073000335801ffff878679801ffff1ff8ec
  | 2, 12 => 0xfc000ffffffc3ffffe000ffe1fe67f99995950f83ff37f9aebfffffff32bfa1c07366cf35d7f99966665654380e6cd9e6ba03c3cf0000f3000001e3ef19807879ffffe007fffffc7dffc00fff3c3ff3cf0007066cf35d0000000000001fe3070e08713
  | 2, 13 => 0xe3332fcfcefb8701cd9b3fdfc000000000000000000001ffffffffffffffff1c07366cffff800007ffff801fffff0007fc003c3cf0f0cf3003fffe3ff1f9ffffffe001ffff8003fffff3ff000000003f0000007ff0007800007878679800000f1e78ec
  | 2, 14 => 0xfc00000000003ffffe0000000381820606208f1fc64c986517f0003fc03ff01f07f80f006001fff807ff81e000000000000e3332ccccaca8701cdfffcd7e07879e1e19e60073e3c7de3b00f00003c000ce0e007f0bf9781ffff878679e01cf8f1ff8ec
  | 2, 15 => 0x3fc000ff003c03801f83fc7dffffffffffff80000000000c3f0f0c3c3cc33ff183800038801fff807ff81e01fff001ffff03ffcf0ffcf3c03ff1e3ff1f9f807e00001f8000000078000000003fc003c00000078f3c6671fffe666565e380e6cd9e6ba
  | 3, 0 => 0xfffff0cfffffe000ffe7f87860000019ff8c1c3821c4c00003ffffc0ffffff8003ffffe1e187879867fe0000e00703fc000ff000fc380001ffcff9e07f8001ffe07f07c03f87fcfff0003fc003f0fffffffffffffffff8000001e00000fff800f
  | 3, 1 => 0xf00003ffffe000f04007879e1e19e60073e0000000000003fc003f00000078f3fe7ffffffffffffe00000001800003c3cf0ffcf3c039f1e3effffffffe0000007ffffffffe0003f0003fc003f0ff183fff7feffe01f800000003e0ff01e0000
  | 3, 2 => 0xffffffffff003ffffe000ffe000001e0001e0000000001e303ff0f3ffffffc00000000000001e1e0078601801cf8001002000000ffcca000701cc000cd6007ff9fffffe78073e3c7de3b000003ffffc00ffffffffffff8000000000001fffff0007ff0
  | 3, 3 => 0x3c3cf0ffff3003fffe3ef1f80000001ffe007ffffc00000c000003fc00000fffff80000007199fe6667e54380ffcd9e6bae3332ffccaca8701cd9b3cd7407ffe01fe007f07c03f87fcfc0fffc03ffc0fffffffffffff800007ffffffe00000f1e7fff
  | 3, 4 => 0xfffff003ffffe000fffe00001e1ff8007ffffc001ffc000003fc03ff00000000000607fffff8786001fffffffff8e003fc0ffffffff83e01fc3fffe00001fe001e07f8003ff9ff3ff00fffc003f01f07f80f0060000007f800001fe000fe07fcf
  | 3, 5 => 0xfffffff000fc3ffffffff000000000000000071fc64c980003f0003fc00000ff0007ff3fe07fffffffffffe380e6fffe6bffc00000000000000000000001ffffffffffff8000000000303ffffc00003ff000007ffffff8000000000001ffffff1e0000
  | 3, 6 => 0x3fc000cc003c00001fc3cc7fc6665fffff950e039b367ffe800f0c003cc030018380040087e0007f8007e1fe000ffe78ccfffffccccaffc701cd9b3cd75f87861e000187f8c1c3821c0ffff03fffc3ffff0007fffffffffffffff87fe000000000000
  | 3, 7 => 0xfffff00f00033fffffffff05807f81e1fe1e7800003c79e3338ffcb3332b2f1c0737fcf35ffffff800007ffc7f19fff994f00000fffff000701cc000ffe1ffffe00000007ffffff8600038ccfbf333bea1c07f66ff37d01fff807f801e01fff0018030
  | 3, 8 => 0xfc000ff000fc000000000f181c666599ff5978e039b367feffffffffffffff1c0737efff7f01fff8000001e000000018000ffffffffffffc00000000fffe00001fe001f8000000001ff3ffffffffffc0fffffffffffff81e1e7ff87ff801cf8f1f78ec
  | 3, 9 => 0xfc00000000003fc0001c00001ffffffffffff807ffc00600c3fffffffffffffffffe6cfffd7fffffffffffe39cfefdffefe03fc000ff003f80001fc3fe7e07f8001fe007f07c03f8798eb8fcfb3332bee1c0737eff35f000007fffffe0000000007fff
  | 3, 10 => 0xfffff00000003fffffe3e000000001ffffffffffffc001ffc0000000000000ff0007ff3fe7fe01fff807fe0380e6018008003c3cfffffffc039f1e3ef1d9f8001fe001f87f8003fffff3ff0003fc003f0ff0007f03fe7fffe07ffffffe000000000000
  | 3, 11 => 0xffc3cfff0cff0039f1e3ef1d9c6665fffffff8e039b3679ae80fff3c3ff3cf0000000000000001f80007800000ff0000000fc000ff000fc3fc001ffcfffe00001e0001e00073e3c7de3b000003fffffccfffff8003ffe00000787867980000000078ec
  | 3, 12 => 0x3c3cfff0cf30039f1e3ef1d807f8001fe007f07c03307fce8000000000000e3f8c8000ca0000007ffff801fe0000007fc0fffff00000003ffe01fff0001c666599995ff8e039b3679affffffc0000000e0ffc7ffc00001ffffffffffe00000001ffff
  | 3, 13 => 0xfff0c003ffffe000ffc1fffffe1ff9e78000000000003fffffffffffffcff37fcffdf81fe07ffff81ffffffcc1fffaffffffff0cff000000000000007f8001fe007f07c03f87fffffffffffffc00000000000000000000000000001cf80000000
  | 3, 14 => 0x3fff00fff03c039f00020041ffffffffffffff8003ff80003ffffffc00000ffffffffffe07ffffffffffe0000000000000fffff00000ffffffffffffffe00001e0001e0000003c7800000fffc03ffc0f00fff800001801e1e787867fe01cf8f1f78ef
  | 3, 15 => 0xe3332ccccaca8701cd9b3fffe07f8001fe007f07c03ffffcfff0f0c3c3cc33ff18387040000000000000001fffffffe7ffffc000ff000fc3fc001ffcff81ffffffffff950e039b3679aebffffffffffffff0000003fe000000000000003e0ff01e00c0
  | 4, 0 => 0xfc000ffffffc3fc001ffcff9e07f81ffffe078e039b3079aebffffc0000033ffffffffc001800000787986600000000071303c3cf0f0cf33fffffffffffe0000000000000073e3c7de3b00000003fc00f000000003f9fffffffffff801ffffffff8000
  | 4, 1 => 0x3ffffffffff9fffffe00001ff800003ffe00000fffc03ffc0f00fff800c0007ffffff807ffe00000fff80cf000000000000000001fff001fc666599995950f83ff37f9be80000003ffc0f0000000000187f999e7e65e743e0e7cd9e6ba
  | 4, 2 => 0xfc000fffff003fffffffcffe00000001fe0007ffffc0000003f0003fc003f0ff0007ff3f8781fff8000000001fff0018000e3ffefcffefbc701cd9b3cd75f87801e1e019ff8c003821c4c0fffffffffff00ffff8ffffffe0007f8007e1c0000fe07f0f
  | 4, 3 => 0xffc00000000001fc666599fff978e039b3679aebf0f0c003c003ff1838704389fe0007ffffffffe000ffe7ffffc000ff00ffc3fc001ffcff9ff8007fe007f87f801fff9ff3c0f0ffc3c3fcc00e7ff8fbc767ffff87fff87e3ffff0018030
  | 4, 4 => 0xf0000f00039f1e3cf19807ff9fffffe78000000000003ffffc0000000fffff870c0007fffffffffffe00000fff800ffffff00000ffc000000000001c7e7dffffff70e039b3679ae8000000000000ffffffffc0007f9f9e6665676380e6cf9e6bb
  | 4, 5 => 0xf0ffc00383ff0000ffe000001ffffe007ffffff81ffffffffffffffff00e00780bc167fffff878679801cf8f1f78ecffc3cfffffff3fffffffefffe07ff9e1ff9e7f07c03f87fcffffff3ffff3ffffffc7ffffff81fff807ff81ffffff0e18733
  | 4, 6 => 0xf0f3003fc60e0000e21fff81fffe1ffff8003ff9ff3ffffffc0003c0fffffffffc667e0007f8007e03e00001e00c003fc0f0ffc03f83ff1fc3fffffffffe1e19e67fffffffe00000f0f3ffc33ccffe7c78fbff6000007f800000000000000000
  | 4, 7 => 0xfffffffffffffffffffffff9fff801ffe01fe7ff003ffdffbc000f3c0033c00007c00f006001e1e7fffff99fffff0007ff003fc0ffff003fffe01fc3fffffffffffe19fe7ffffffffffbc00003ffffc00e0f800003f987ffffffff87ffffffffffffff
  | 4, 8 => 0xffffffffffffc039f0000f1c007879e1ff9e6707fe3c7dfff00fff3fffffcffffffffffffffe01fff807fe000000000000003fc0fffff003ffffffc3ffe1ffffffffffe67fffffffffff00fff3c3c33cce0ffc7fffc767ffffffffffffffffffffff3f
  | 4, 9 => 0xffff0003ffe00000ffe1ffffffffffffffffffc7dfff3ff0f3ffc33fcff0007ff3fe7fffffffffffffc1ff8ffffffffffffffffffff83e00000fe61f87861e1e619800000000000000003fffffc0ffffff8f3ffe000007f8078003e0ff00000c0
  | 4, 10 => 0xfffc0ffff0fff83e01fc3fe7ffff81fffffffffffffffffffff0003ffc33f0ffe7c7ff3ff7fffe07fff87fe000000000000fc000f0000f03fc001ffcf199fffffffffffffff3e3ffdffbffffffffffff0ffffffffffff81e007ffff819ffffff017ffc
  | 4, 11 => 0xffc3cf0f0cf33ff9f1ffef1d9fffffffffffff00003f81fc3ffffffc3ff3cfffffffffffffffffffffffffffff00ffffffffffffffffffff83e01fc30001fffffffffffffffffffffffc3fffffffffffffffffff0fffffffe07f8007e1fff00fffffcf
  | 4, 12 => 0x3fc0fffff03fffffe000ffe000001fe001e07f8003c79ff33ffffffffffffffffffff3ffffe0007fff87e1fff00ffe7fff00000fff0c003ff9f0000ffc007f81ffffe07f07c03f87fcfc0ff03ffffc0f0000000000007fffff8786798000000000000
  | 4, 13 => 0xf00003c003e01800704389ffffffffffffffffffffff8ec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d554f5550fffb5091ffcff9e97f80abfe0bfd45c8bb87dcfff5553fd543ffff4247ff3fe7b7fea7aff87ffdbf6afffffff92aabaaaaf003ffffea9755e0daaa9eaaa1ffe2a123ef9f73d0cc01133012a28291660f31d7ffffffffffff25295ab4550f
  | 0, 1 => 0x27c3ca0a0ca01179f1e3e51c096e80abba0bf94148bb87dcfdb555155543ff0000055a2a87fffffd5557d01ffffffffaaf092aabfffff003ffffea97ffe0dfff9ebff9fff6ffebffffffc9f0f3c3c33cc45e7c78fbc7637ffe50556501dbffafffaaf0
  | 0, 2 => 0x4bfc055ff05ffa3e45fc3fe7fc666599995951e179b3679aebffffffffffff9294ad5a2a8793e1e787867988bcf8f1f78ecffffffffffffe4a52b568aa1e4f879e1e19e622f3e3c7de3b24aaac2aabc0012bdb800c01812a0a500005008a848f1e28c0
  | 0, 3 => 0xb7ebfaaaafa03fffffebf55e005051e1e180022f3e142de383f5553fd543ffff4247ff3fe7da01fd5007d00ae8dd11e08c00000000000001b5ad4a9755e0daaa9eaaa1fff6a123ff9ff3c0aaac02abc0000bdb800c0187eaaa7faa87fffe848ffe7fcf
  | 0, 4 => 0x555505fd05010204ba9e96e80abba0bfd4148bb87dcfc00001555417f000000002a87a5fe02aff82ffd1f22fe1ff3f27c3cf0f0ca01179f1e3ef1c0daaa800001ff800002ad0003e4aaafebebc00fffffaa5fd786c1e1afaf9aff743070e0d71f
  | 0, 5 => 0xfd554ff550ffffd091ffcff9edfff9415594062fbe3efca3824aaafffffc00fffffaa5fff87eaaa7faa87fffe848ffe7fcffffffaaaafa024a52b5680000daaa9eaaa1ffe2a123ef9f73fffffffffffffbebfbf7efbdfb7ffe7affe7ffdbffafffffff
  | 0, 6 => 0x6fffcf5ffcfff17df1f7efbdffaaa9feaa1ffffa123ff9ff3d2ff0157fc17fe8f917f0ff9fc9555fffff801252950005500ffffffafaff33fffffffff5f84ad2fe0b47e622ad3fc7be37095053c1403cc4542478f3c6636aaa0000050000000ab40000
  | 0, 7 => 0x4bfc055ff05ffa3e45fc3fe7fffffffffff405f5fdfbf7dec09fafe82abe8045ffff8fd47849555fffff801fffff54bfff04bfc000aa0003a3e45fc35461feeed55115405f179bbf68ac3f5553fd543ff9200055a2a87ec1e187879867743070e08713
  | 0, 8 => 0xffffffffffffefafefdfbef7fffffffffffffffffffffffffff5552a800280ff4247ff156013e1e787867988bcf8f1f78ecd83c30f0f35fee860e1c10e3e97f80abfe0bff47c8bf87fcfff5553fd543ffd74247df3ee7f3b9b54445500fadeefdfaaf0
  | 0, 9 => 0xef776ddddaffcf0bcddfbef7f25557ffffe007ffffd52fffc3ffffeaaabe80bebfbf7ed1587eaaa55000501fe848ffe2ac027c14a0a00a01178d1e3e51c125557ffffe007ffffd52fffc3605003c14033ba0000700381c80007faa8001fe84854a7fc0
  | 0, 10 => 0xfffffffffffffff5bbffcff9e4f879e1e194022f3e3c7de38095053c1402804542478f3c6075ff96effd6ff797e6ef9f7bffffffaaaafa03ffffffff55e096e80abba0bff4348bf87fcfe4aaaeaaabc00bebfba24d1587ffffffffffff25295ab4550f
  | 0, 11 => 0xfffffaaaafa03ffffffff55e04f879e1e19e60253c3875c2b1b5553d5543ffed4247ff3fe7a5fe02aff82ff51722ee1f73f6d55405050ffc000015680a1ffaaa9feaa1ffdf0103bf1de3ff5553fd543ffff4247ff3fe7c9555fffff8017d7f7449f7b0
  | 0, 12 => 0xe7f3ea8a8ea00f2beddbb4561ee67f5511f401f97ff37e8bc12ff0157fc17fe8f917f0ff9fffffffffffffffffffffffffff733feeccfea8fcbff9bfcdf56807f5401f400b8374078030125501555417fe86917f0ff9ffeaaa7faa87fffe848ffe7fcf
  | 0, 13 => 0x4bfc055ff05fea2e45dc3ee7ffffff5555f407fffffffeabc12ff0157fc17fe8f917f0ff9ffffffffffffff25295ab4550f92aabfffff0024a52a000aa0125557ffffe007ffffd52fffc09f0f3c3c328045e7c78fbc7013e0a787807988bc68f1f78ec
  | 0, 14 => 0xfffffaaaafa03ffffffff55e04fd7f4155f4022ffffc7ea3c3fffffbbbbfaabebfbf7ef35d12a0a782807988a848f1e78cc92aabfffff003ffffea97ffe1ffffff5f5fe65f5fdfbf7caf3ffffeaaabe80ffd6efff156013e1e7afae7fe8bcf8f1f7def
  | 0, 15 => 0x27c3cf0f0cf31179f1e3ef1d9feeedffbb5ffdf179bbf7defe4aaafffffc00fffffaa5fff813e1e505065008bcf8f1f28e0ffffffffffffefafefdfbef7e4f879414194022f3e3c7ca3800aaac02abc006dd6eaa5156025fe000550001d1f22fe1aa30
  | 1, 0 => 0xfffffffffffffffffffffffffb7f86bffe6bfdd5c9fb87dcfc9f0f3c3c328045e7c78fbc706d5f587d7f867757b70e1873392aabfffff5ffffffea97fffe00000aaaa0bfb6b5a952ffffd255ad5557d7fe844aff03f87fffffffffffffffffffffffff
  | 1, 1 => 0x27c3cf0f0cf31171b1e3cf199deeed11115401e179bbf68ac09f0f3c3c328045e7c78fbc707ffffffffffffffffffffffff27c3ca0a0ca01179f1e3e51c125557ffffe006bfbf542df7809f0f3c3c328045e7c78fbc707eaaa7faa87fffe848ffe7fcf
  | 1, 2 => 0xf3bbbfffffcaafafef9b3ef74dffa9ebfe1fff6fdabffffffd25501555417fe84007f03f87f3b9b7e6e57dcfadeefdffefeffffffffffffffffffffffffffffff5555f407fffffffeabc1b555155542800000055a2a8013f5ff87d7f988bffff1ff8fc
  | 1, 3 => 0x92aabaaaaf5ffffffea9755ffffffffffffffffeb77ff9ff3fffffffffffffbebfbf7efbdfc955585557800757b70418230fffffaaaafa03ffffffff55e1b07861e1e619dd0c1c3821c4c9f0f3c3c33cc45e7c78fbc76254b4787860668bcf85ab78e3
  | 1, 4 => 0x92aabaaaaf0024a52a00000016fd7ffffffe66bfbf7c7df7b3fff53fffc3fffffb57ffffffec1e185051801743070e082106d554f5550fffb5091ffcff9e00000000000020a0204082101bff53d7fc3ffedfb57ffffff9354a2aff8501d1f22555ff30
  | 1, 5 => 0x27c3cf0f0cf31179f1e3ef1d9b7fd7ffffebffd7edff87fcfe4000c2800c001200280000007fffffffffffff5fb7ff5ff3f4bfc055ff05fe02401540aa1ffaaa9feaa1ffffa123ff9ff3f8cccb7776b7f3c2f366cfbdffffffffffffffffffffffffff
  | 1, 6 => 0x27c3cf0f0cf3002121428a0184f879e1e19e614464a9534872dfafffffffccffffffaffffe21b802a6e02dcd0d22fc1fe3e93c035af035314b84be02f0584f879e1e19e622f3e3c7de3b09f053c3c03cc45e3478fbc760000000000000dad6a54baaf0
  | 1, 7 => 0x4bfc055ff05fea2e45dc3ee7fffffffffffffc94a56ad1543fceeeeaaabe00bebfbe6cd1587fffffffffd01fffffffffff0fd554ff550ffe48a4556baa7ffffff5555f407d7edffd6a8c3f5553fd543ffd74247df3ee7fffffffffffffafefdfbf7def
  | 1, 8 => 0xef776ccccaffcf0bcddfbcd7fb7fd7ffffebffffffffaffffc0aa0002a8000e8f912a0d5187ffea55550501fff6afffaaf092aabfffff003ffffea97ffe0dfffe0155fff805edead600fff5553fd543ffd74247df3ee793e1e52d2e5668bcf8f1f2de3
  | 1, 9 => 0xb7ebfffffff324a52b428aa184f879e1e19e622f3e3c7de3b2dfafffffffccd7d6ef8f3ee66c0a02faa82ff740000e0570fb7ebfffffff32fafefcbbef7897f80abfe0bfc2c922aa9573fffffffffffff9294ad5a2a87a5fe02aff82ff51722ee1f73f
  | 1, 10 => 0xfd554ff550ffffd091ffcff9e4f879e1e19e622f3e3c7de3b3ffffffffffffbebfbf7efbdfffffffffffffff5fb7ff5ff3f48140555505fc00000140aa1ffffff5555f40494a56ad000009f0f2828328045e7c78f947013e1e787867988bcf8f1f78ec
  | 1, 11 => 0x2aab00aaf00002f6e00300616fd7f5555f406bfbf7c7ca38240002a800000ff4242a515607ffea7fff87fffff6afffffff4bfc055ff05ffa3e45fc3fe7e05556abffebf805edc00754fe40003fd54000ff4242a53fe013e1e787867988bcf8f1f78ec
  | 1, 12 => 0xffd7cfff5cfffff9f1ffeffdffffffffffffffffffffffffffbdddbf776bfffd6f77ffffff93e1e787867988bcf8f1f78ec27c3ca0a0ca01171b1e3c5181e7777ddddf955f5fdf3679ae9b555000003ff6d6b57ffd57f93e0a787807988bc68f1f78ec
  | 1, 13 => 0x2a8055ff0003a3e44a83fe61ee66ddd995d51f97bb37f9bea488afbb33c003f2ffa25f37849555fffff801fffff54bfff002aab00aaf00002f6e003006125557f5f5e007ffffd52febc1bfff3d7ff3ffc5f7c7dfbef7dbf5ffffffd01afefdf1f7de0
  | 1, 14 => 0xe3332ddddadfcf0bcd9b3ef7fb07861e1e6005d0c1c3821c43fffdbfffebffbebf377efbdff199966665654785e6cd9e6bafffffaaaafa03ffffffff55e0dfff9ebff9fff6ffebfffffffeffeffffff7fbebfbf7cfbdfedff5fffffaffffffffebffff
  | 1, 15 => 0xff776ffddaffffdbddffffffffffffffffffffffffffffffffffffffffffffffd6efff3fe793e1e7afae7988bcf8f1f7dec6d55400000f30000015680019cfe7df9f9df71e57dbb77daf89f0f3c3c33cc45e7c78fbc767ffffd5557fffffffffffaaff
  | 2, 0 => 0xfffd4ffff0ffefaec5dfbef7fdeeed99995d51e179bbf79ae90cc01577417f28291660fb9f81e002878029881c20f01782c92aabfffff003ffffea97ffe1fffffffffffffffffffffffffffffffffffffbebfbf7efbdfb7ffe7affe7ffdbffafffffff
  | 2, 1 => 0x2541400000f30000014280018055560155e00005edc00600c2d00fea803e801706e80f006077bbb666657fe785e6efde6bf00000555505fdb5ad4a97ffff25557ffffebffffffd52ffffd2ffad57ffd7fe8fdbff0ff9f8154000550000017220018030
  | 2, 2 => 0x6d55400000ffc00001568001e00000000000036b5a952eabc24aaafffffc00fffffaa5fff871ddde6777e54797f7cd9e6ba6ffff00aafffc02f6f56b007ffffff5555f407fffffffeabc20888bf3728007d6f72a5ff7837ebe787867fe8bcf8fbf78ef
  | 2, 3 => 0xf333beeccfca8fcbff9b7cdf4dffa8abfe1fff47c8bfd7fcfd25500000017f000005500007c800185001800741070408210000005555000000000000aa01faaa9feaa1ffffa123ff9ff3fffffeaaabe80ffffffffd5787ffffffffffffffffffffffff
  | 2, 4 => 0x1b5ad4a9755e097fd6abffebff47edff87fcfed00fea803e801706e80f006049555fffff801fffff54bfff0fffffffffffff5f5bbf7cfb9edaaa800001ff800002ad0003d2ff0157fc17fedfb57f5ffff8000000000000d0d22541aa30
  | 2, 5 => 0x88900225001074322041080311920646a08c148440800407ffffffbfbfeebebfbf7efb5f000002aaa82fe00000000550fffd7caaa0ca03ff9f1ffe55c000000000000000148800600c09f0f3d7d73ff45e7c78fbef7fffffd5557d01afefdfbf28e0
  | 2, 6 => 0xdbfebaaaaf003ffffffd755e000000aaaa0bf800000001543fffffffffffffd7f7efdfbef7fffffd5557d01ffffffffaaf00c444000003550501064c108b2000614006000900140000001bf5f3d7d73ffede7c7ffbff793e1e787867988bcf8f1f78ec
  | 2, 7 => 0xfffffaaaaffffffffffff55fe4f879e1e19e622f3e3c7de3b24aaafffffc00fffffaa5fff87febe7ffae7ff25090ab4550fffffffffffffffffffffffffff67e79f9f79ddf1f9f3e79eedbfff282ab280edffd7ffd57849555fffff801fffff54bfff0
  | 2, 8 => 0x4bfc055ff05ffa7e55fc7feffffaf9ffeb9fffff3e3ffdffbe4aaafffffc00fffffaa5fff85bf5fd5557d01ffffff5faaf027ebff0faff3117dfbe3ef1d800000222202aa0a0204086517ffdfbfff7bffbeafb77efbdffffffd5557d01ffffffffaaf0
  | 2, 9 => 0xffffffffffa03ffffffffffe000000000000036b5a952eabc000001555417f000000002a87c9555fffff801fffff54bfff092aabeeeef002fafee893cd60902800000019800000280000fffffeaaabe80ffffffffd5787ffffd5557d01ffffffffaaf0
  | 2, 10 => 0xe7336ccccaea8f0bcd9bbcd744f87941419e622f3e3c7ca3b00aaad57ffd7f00bdb800ea9fec1e187879867743070e08713000005555053000000000aa19255575555e007ffffd52eabc00aaa002ab00000bd9000c0187eaaa7faa87fffe848ffe7fcf
  | 2, 11 => 0x92aabfafaf003ffffea97f5e16fd7ff5f5fe67fffffd7febf38cccb3736b3b3c2f366cf3ddc9555fffff801fffff54bfff06fd7cf0f0cffd179f1f7ef1dfee67fdd99fd51f17df3779aea0a8abf3f38003cafb224fb5813f5ff87d7f988bffff1ff8fc
  | 2, 12 => 0xfffffffffffffffffffffffffee67fdd99fd51f97ff37f9bebffffffffffffbebfbf7efbdfffbbb776657557c5e6efde6ba25414f0500f3115091e3cf1996fd7ffffff407fffffd7fffc1bfff3d7ff3ffacbf977efbdf8000000000000501020408210
  | 2, 13 => 0xe3332dcdcadb8f0bcd9b3ed7c0000000000000000000000003ffffffffffffbebfbf7efbdfc9555fffff801fffff54bfff027c3cf0f0cf3117bf5e3ff1f9faaa9feaa1ffffa123ff9ff3db555000003ff0000055a000792a0a782807988a848f1e78cc
  | 2, 14 => 0xfffffaaaafa03ffffffff55e0301820606208e1a8244882506d00fea803e801706e80f00600155580557800012950000000e3332ccccaca8f0bcd9b3cd756fd7ff5f5fe66bfbf7c7de3b12f50157d417fe8e107f0bf9793e1e787867988bcf8f1f78ec
  | 2, 15 => 0x4bfc055ff05ffa3e45fc3fe7fffffffffffffc94a56ad1543f60f0c3c3cc33ba18387043898155580557800017b7001803027ebcf0facf3117ff5e3ff1f84802800001400000000500002d5053fd543ccd742478f3ee67199966665654785e6cd9e6ba
  | 3, 0 => 0x92aabfffff0cfffffea97ffe6902800000019940408382084e4aaafffffd7ffffffaa5ffffec1e187879867742050e00703fd554ff550ffffd091ffcff9e97f80abfe0bff47c8bf87fcfff5553fd543ffff6b57ffffffb6aaa000007fe00000ab4000f
  | 3, 1 => 0x92aabfafaf003ffffea97f5e04f879e1e19e622f3e3c7de3b095053d5543ff4542478f3ee7fffffffffffff25295ab4550f27c3cf5f5cffd179f1e3efbdffffff5555f407fffffffeabc3f5553fd543ffff4a57ff7fefda01fd5007d002e0dd01e00c0
  | 3, 2 => 0xffffffffffa03ffffffffffe04a829e0a01e622a123c79e333ffffffffffff9294ad5a2a878141400506000014b0001002092222ffdda002f8bcc893ef61ffffffffffffebfbf7efdf7be4aaafffffc00fffffaa5fff80000000000000dad6a54baaf0
  | 3, 3 => 0x27ebff0faff3117fffe3ff1f9255575555e007ffffd52eabc24aaafffffc00fffffaa5fff87199de6667e54785f7cd9e6baf3332ffddacaaf8bcd9b3ef7497f80abfe0bff47c8bf87fcfc0aaac02abc006dfffaa5d57812a0a7aaa87fe8a848f1e7dcf
  | 3, 4 => 0x92aabfffff003ffffea97ffe125557ffffe007ffffd52fffc00000000000000000000000007fffffd7d7d01fffffffffaf04bfc055ff05ffa3e45fc3fe7ffaaa9feaa1ffffa123ff9ff3ed00fea803e801706e80f00606caa07faa82fffe848fea7fcf
  | 3, 5 => 0xffffffffffffffffffffffffe00000000000020a0204082103f5553fd54280ff4247ff3fe07ffffffffffff7d7f7efdf7bffd554aa000a02480015680001ffffffffffffc94a56ad1543db555000003ff0000055a0007dbf5fd5557d01ffffff5faaf0
  | 3, 6 => 0x4b74044cc05fca0a45dc3cc7fc6665bbbb5951e179b367dee800a0c0028c000018380040087eaaa7faa87fffe848ffe7fcfef776ccccaffcf0bcddfbcd7fb07861e1e619dd0c1c3821c4ffff53fffc3fffffb57fffffffffffffffffff25295ab4550f
  | 3, 7 => 0xffffffafaff33fffffffff5f8dffa9ebfe1ffe2e923ef9f73faddcb3332b7f3c2f377cf35fb6aaa000007fe82808bb6084f82222dddda000f0bcc893ef61fffff5555f407fffffffeabc39ccfbb333baa3d2ff66ff37d0155580557800017b70018030
  | 3, 8 => 0xfd554ff550fff5d091f7cfb9fc6665bbbb5bf9e179b367deffffffffffffffffffffffffff8000000000000000000000000ffffffffffffe4a52b568aa1e00000aaaa0bf800000001543fffffffffffffffffffffffff93e1e787867988bcf8f1f78ec
  | 3, 9 => 0xd81400a000002e80001c00401ffffffffffffc95edead754fffffffffffffffffffffffffffffffffffffffffffffffffff4bfc055ff05ffa3e45fc3fe7e97f80abfe0bff47c8bf87fcff9dcdb3332bee3c2f376ef35f000002aaa82fe00000000550f
  | 3, 10 => 0xfffffaaaafa03ffffffff55e125557ffffebffffffd52ffffc0000000000006d4242a515605a01fd5007d002c0d501c008027c3cf5f5cffd179f1e3efbdffaaa9feaa1ffffa123ff9ff3ff5553fd543ffff4247ff3fe7fffffffffffff25295ab4550f
  | 3, 11 => 0xffd7cfff5cfff5f9f1f7efbdfc6665bbbb5bf9e179b367defdbfff3d7ff3ff8094855a2a878001580007800000950000000fd554ff550ffffd091ffcff9e4a829e0a01e622b1a3c7de3b24aaafffffd4cfffffaa5fffe000002828029800000000500c
  | 3, 12 => 0xb7c3cfff5cf335f9f1e3efbd897f80abfe0bff47c8bf87fcfc00000000000041404081042049555fffff801ffadd54a7fc0fffffaaaafa03ffffffff55e1c666599995bf9e179b3679affffffeaaabe80ffffffffd578000002aaa82fe00000000550f
  | 3, 13 => 0x92aabfffff003ffffea97ffe1ffffffffffffc94a56ad1543ffffffffffffffeffbffeffdfedff5fffffaffffffffebffffffffffffffffe4a52b568aa1e97f80abfe0bff47c8bf87fcfffffffffffe809294ad5a2a8001414505060008bcf850b28e0
  | 3, 14 => 0x2aab00aaf00002d6a0020041ffffffffffffffeb77ff9ff3ffffffffffe80fffffffffff87ffffffffffff25295ab4550f6d55400000ffdb5ad5fff55fe4a829e0a01e622a123c79e3300aaac02abc0000bdb800c01813e1e787867fe8bcf8f1f78ef
  | 3, 15 => 0xe3332ccccaca8f0bcd9b3cd7497f80abfe0bff47c8bf87fcff60f0c3c3cc33ba18387043898000000000000dad6a54baaf0fd554ff550ffffd091ffcff9fffffffffffd55f5fdfbf7deebffffffffffffffd6efff3fe780000000000000a04800a00c0
  | 4, 0 => 0xfffffffffffffff5bbffcff9fb7fd7ffffebfdf5fdfba7deffffffeaaabeb3ffffffffd579800000282806600000000050327c3cf0f0cf31b7bf5ebff5f800000000000022b1a142ca38000001555417f000000002a87ffffffffffd01fffffffffff0
  | 4, 1 => 0x1b5ad4a9755e0daaa800001ff800002ad0003c0aaac02abc0000bdb800c01836aaa000007fe00000ab4000f0000000000000000000000001c666599995951e97bb36f9be800000000000000000000000079999e7665e547c5e7cd9e6ba
  | 4, 2 => 0xffffffffffa03ffffffffffe125557ffffe007ffffd52fffc3f5553fd543ffff4247ff3fe78155580557800017b70018030efffefdffeffef2feddfbef7fb07801e1e019dd0c083821c4c9faffd7fffff45ffff8ffefffeaaa7faa87fff4800ff47f0f
  | 4, 3 => 0x5fc00000000001fc666599995951e179b3679aeb60f0c3c3cc33ba1838704389feaaa7faa87fffe848ffe7fcffd554ff550ffffd091ffcff9ffaaaffeaa7ffffa137ff9ff3c9f0ffc3c3fcc45e7ef8fbc764955585557800257b70018030
  | 4, 4 => 0x27c3cf0f0cf31179f1e3ef1d9ffffffffffffc94a56ad1543f6afac2aabc00babdb870c1187ffffffffffff25295ab4550f6d55400000ffc00001568001feff7fffffff75f5fdfb77def80000000000006d6b52a5d578759b966665676785e6cf9e6bb
  | 4, 5 => 0x2aa8f5ffc003b7ff4a97ffe1b7fd7ffffebffffffffafffffffffffffffffd2f5afdabe97ffffffd7d7f99afefdfbf78ecffffffffffffffffffffffffedfff9ebff9fff47ecbfd7fcffffff3ffff3ffffffd7ffffff8155580557800517b70418230
  | 4, 6 => 0x902830f0f3002e860e0810e21fffa9fffe1ffffe923ff9ff3ffffffebebfccfffffffffd7e5a00a550005002e04801e00c04bfe8f5ffc5ffb7ff5fd7ffffffffff5f5fe67ffffffffebf2df0f3ffd73ccffe7c7afbff6480007faa8001240000005500
  | 4, 7 => 0xfffffffffffffffffffffffffffaa9ffea1fffff1a3ffdffbc900f280032800506c00f00605bf5fffffff99ffffff5ffffcdbfc0ffff05ffffed5fd7ffffffffffffffffffffffffffffe4aaafffffc00fafdbaa0ff987ffffffffffffffffffffffff
  | 4, 8 => 0xfffffffffffff5fdfbf7efbde4fd79ebff9e676ffebd7ffff3ffffffffffffffffffffffffda01fd5007d00240950140000dbfebfffff003ffffffd7ffe1ffffffffffe67fffffffffff1bfff3c3eb3ccedffd7fffd7e7ffffffffffffffffffffffff
  | 4, 9 => 0x92a80ffff0003ffed4a97ffe1fffffffffffffffffffffffffff5f3ffd73ffffc6c7ff3fe7ffffffffffffffffffffffffffffffffffffffebf6ffebfe7fb07861e1e619c90814280140edfafffffffccffffffaffffe48015d50078002e0dd00a00c0
  | 4, 10 => 0xfffd4ffff0fffebe45febfe7ffffffffffffffffffffffffffff5f3ffd73ffffe7c7ffbff7fffea7fff87ff25200ab4550ffd554fa500f33fd091ffcf599fffffffffffffffbf7ffdffbfffffffffffffffffffffffffc9f55fffffa99ffffff4bfffc
  | 4, 11 => 0xffd7cfaf0cf33ff9f1ffef5d9fffffffffffffd6a57fd1fc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebf6ffebfe7fffffffffffffffffffffffffffffffffffffffffffffffffffffea7fff87fffff6afffffff
  | 4, 12 => 0xdbfebfffff5ffffffffd7ffff6a829feaa1e67fa123d79ff33fffffffffffffffffffffffffffea7fff87fffff6afffffff92828fff5c003ff9f0a96ffc1b7fd7ffffebffd7edff87fcff6ffafffffd7f9294ad502a87ffffffd7d7f9925295ab4500c
  | 4, 13 => 0x120f00143c033a81810704389fffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 618 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 618 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 618 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 618 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 14
  | 6 => 194
  | 7 => 1033
  | 8 => 555
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdb33f650d2fdcd6ec88150eea09772c390ff8452889d867a83ff767e69a28949321913193098c39a27ecf0961eaa05370a0568550036d6dc
  | 6, 0 => 0x51b13e0c4ecc6c944d8792484cfe34a34b2545b2497d9462495494fa4919a340487d011346c17b604525d6554321184c40f7fddb4083c35a406b1781405f032a404ea8233d18ce7a3ce5c9033bb708c23b2368913b162718399e4cee39450f713898430c37aecd1436a05ce0363b6df6357b0fc134b3aee232abe6ee3229457c31478d4f30de5e8b2e7857562c14dabd2a1e544828fc4ff8274de056262265262601fa8f25f16da825ebd45123d0c4a523bbdc1222422f8c1cddaaf01b9b700117fb32f9154817b413907ecd13863b64136fbfc40dec91560d2e06970c7beff90bfb55720ae0a36a0912c285067a01ff0643f13e05325d6d035738af031df0d2
  | 6, 1 => 0xa4295ec4a3e0c473a3780be8a300ccbb9fe3125c9fd635639ed963219df3cf5a9c9933709b8d484a99d2d1fb9835702b96cda99a958b28f39547ed5b9529cc2b92103aed91a07a38906bafea8afc86068a72b48189553ce188c41c4b87ca9f35873d9d5b86ae4bb38664e6a583277bba812b696a7fab7d917c4a9fd37acb99c27aac91027a04b336756d13d5743815e5718401977171f7fb711539bd70afc7e0709f4b8b6ec2e2466e7844a06e5465246cf1472a6b7154076afe7a0b6aece4e8699b39986998740d67c2c15467a03dc6662d07496376ddbb62a910dc6027466b5fb609095fa778bb5edf3e5a5b3ca4655a5943b859c6aa7856bd98f555f1f0d7
  | 6, 2 => 0xfe3f0381fc5e6085f9d3310ff9bc36cff8733a69f776b4bff70c97cbf66aca8ef1eeaaa8f0684935edf7a442edcfceb6ed6113afea05d0ffe9cc9242e9519011e83ddc47e7d14092e507d68be4d51020e4a5e4b8e0614b12e05bdf81deebb40cde23d160ddea8c1ddc5ea6c9dbd9488edbd68303d690940ed600b255d3afd156d2a3837ad2787d18d15c2996d124cbedceede554cde12d76cc56b154c57977a5c4d176cbc4392063c180aa48c06456c6c04d2aa0beaa879bbdf8c20aba3e9c41b9262283b917527bb8e5aa46b67d0312b4c9d476b481a4d5b3628307b2b3d606b0dae52caf633359af28800aac6ed6afaaf2d4cda9d6814ba82e4fb3a44db1e9
  | 6, 3 => 0xfefd2283fe6f10cb
  | 7, 0 => 0xdee612a0d69f8b30d5176070d4eb07c0d1898a10cd142340cbe7aec0c7697f70c71dea90c51f0e90c4aed7e0c33e2950c1b80000c1a8ae60c108e8f0c0893570be626c50b9cd77b0b90e4b00b3b99760ac65b250a9bb57a0a91bd830a577950099bbbfc0998f6710975d7d208ff05a50854b33408426d4b083b5b85079798d6076ca8b5073101d6072b8fbc071e4742069a9c1e06931115062a64c9056c0a580538722e052b32000508f76c04f27c6e04bc783904b758f404b3b9c50469870f0414915903dbec1603d6dea703d4191c039d8bc8034829b802bf725f02af43b60285c8da025be6850218019b01db3ac10139acb000fe0bba00ddacaa006f4674
  | 7, 1 => 0x2095c482208cfc25205b4efb1ee633fa1e4bb9171dac1cbd1d69b1791d1043301d08615f1caf01861cadccc41c9b82401c8dd8af1c1b4f211c16004e1bbca6341b93884a1b37b0251ad7126d1acd78dd1aad67fe1aa030a61a609bfb19a37236198d37cb1931313f1874ded017c643f8175808f017115e6916ff47ca16a045db166030cc163044fe162304d0160187df15cdc5e314a2713213db80c413b7452f13b0044513a885501399e5af137d159a130fd46b12f79db512c267c91268610c12344f2212210860120d0f3e11ed677b11ec4a091184775f1101aadf10e7060f106aac061067e67b0fd0eae90f544ec70ef2a0f10e9bbe830e9753610dfabeab
  | 7, 2 => 0x2f40f00d2ea3ef8d2e51cea52e1821642dc2b55f2d3c4e342cf96dc72cf1b2a32cdd6e902cb24ee02c76e7bc2c5b9b5e2c46766c2c0bc31d2bc41b672ba14e5f2b986fc92b527f732b4fb9e82b4a4e572a9188422a4e6ff52a365acb29ea602029dce86d29da22e229c6c2d429529a61291bb89a291505c128fb3b4428d8faf328b3b5a72891e9e227b7cc6d278b7ca527658a05274d159f26c7b764268b58172650a4c8263606932616ccf425c807b92580766c252993fe24dbb8c024d2d63e24b2ba81247d0fd323df4b8223dc85f723d66c0123a126b023977c0c237cdf75236221852307a13a2303c0fb2273fc4021f97daf21e0260020ef212b20e55250
  | 7, 3 => 0x3c3132a73b8dcaae3b7c20d93b7ba0d23b56b80b3b2e2d9b3a6dfa2b3a4f43d53a2551873a13611739cae2fd39caa023398866643926d0fb39170b0e390a1faa38e8d8a337235dc3370c12e636e9b4de36a54b323679b01d3678493c3652973f362166ce3610934135d2ac5935c8ed5935179ab53506e00b34f43fd534ee810e34d71e5234d458c734cc2cbc34bdc6a334bb0118341521d833f4f10c337f3c94336bcf103347b6d5332c4b1d32dee432327c845f32607e9c3233e70f31e4291431cb1f323164e7e8313b3d793122f44330fdb59830cc821c30be63353020404e301b0d4630166e86300dcf042fce003c2fc644812fc206492fab20bf2f43b598
  | 7, 4 => 0x4be2eb4c4b1d24574b01ae4b4af7ca634af6c6034abd17144ab3b23d4a80849f4a1cc89e495d7fa1493fe198493037e2492d7257490a59da48f03d514803ee5847b0c9be47227eea471e84a9462bf69345f0d75245d18b134567e38b452fd3f844be2f5544aaa5a544a83e89449cab7f44902830446036eb444e344d43c02be1438a343e438657244361a93f427c61e9426c37d542652395425cbab842331049422c28b842239d844173eeaf412b806d411d36194112e01640b0f8cf4088dc534082729a404261af403878c83fe06fdc3fd7371e3fa462ac3f61959f3f4384b93f0ca2f23e9706b43e8956f83e5784fc3d57ec1e3d536e2e3d459d153c58ab68
  | 7, 5 => 0x5d81b6995d448e255d2738d75d2251fb5cb9cc0e5c8581a55bcef71f5b72c7095b4549cd5ae670115ae63bb05aa9b1995a3f1ea55a25d2055a022caa59775ad458ff5b2158ee558458e63e3958a89c8e581c756d5801c42a57896fd05756bf3657105f8757070c4f56c95de356c64e4356650c995627727b55e3890655d15a3455cf1240550f262354f0ea98547a41505403f6e653f4d42853877f1852f635d4529a49d8516870d55135259f51326014512a4ed85123498050ffbcde50d842ac50bcc399508cb8125020cc4350163bdf4fe997fa4eec50ff4dde64914dd2f6ac4dcababa4d599d444d5727714d3320ad4c940c4e4c7a7c9d4c76b6584c350c63
  | 7, 6 => 0x6d309e626d0372a86cd6c8606c73f33e6bfb4b7e6bc734426b72a6146af397156ac5e3956ac05b6869fb154c6989a0f669840b4f68f996fa6889e0736880bd9d6810f87c67d0742167cc19c667be211367bc2ba967ba188f679e922067886c836770f194675cdf6966e7107d66c92d0466afd5556689ded76604f7c465cee4de65a0717365865242657a267a64e7d4c5648f60be64456bb163e67dd563e0daa3630d969562e9a1cf62d1bbfe62ccf2c46274b22b626fbeda61b8fef3614187b8610e0eaf610723526105ed1760da198d60c7496560ad96c6608021b65fc444005f80e1005f7e12cc5ef28c9d5e91c3d35e7eeda35e2af37d5e0501665d8b5095
  | 7, 7 => 0x7fa21db87f34ac6f7f16c98d7f0181c57e5e499c7e36f1407e2b6b0d7e1641fe7e09bf007d9d1b4f7d6c15fc7d4e079d7d3698b97d319fc57d17b4527c35fc257bf5e21c7b6057077b3c6fc47b2246947ad3412c7a804b167a7bde1f79f6d08479739b367966c62c7897571878273e6277d0a064775bb929770df731769aab277671f94a763e52c0761b00327567283f750cc31e74ae44da7422bf8973fad5ba73a2247d729972dc72395a8871b92228719afeef719899b9717cb6c070f0696570e2a20970dfdc7e70abd6ca708d871c7075e59c70697379705096566fbc41e66f8996a36f703ef46f1ec3496eb3f09e6eaa4ae86e295eb96db19ede6d3363ed
  | 7, 8 => 0x8ff2cada8faa386b8f9cdb348f561c6c8f212ce38f0e14ce8eec82708e1bccad8e0f87228deb1aab8de891008de299388dc0fb368d9f7cfb8d983e968d4c72af8d31ab898c5bedf68befe1b18be79df08bcb13fc8b74f7bb8b7232308ad60a1f8ac96ee18abe55c88a6c67b389b5cde589aeb17089a81592896d434e896c9c9e8955c375882df26788100a5d8805ca0187d6fd64879cb8be8706894b86a83d2386a57798864a17618611d767860495ee8561294c8530b54b846c584a846045eb842f58ea842ce8478422344c83e2b03383d5cc5e8389776d8386b1e283420aeb83273451829bc4ac81919141818ecbb6812d36fe812ca2578031dae57fd5d107
  | 7, 9 => 0xa13bc272a01da0619fdbda659f25729f9ef5815a9ee8402f9e9ddfd89e94a6369e57715f9db3b2ca9d693aad9d2c109c9d1992669d09b6859d020e569cbee8b19c9face29c5450049bef06e99b69b2ca9b02a3d69abd2e659a8f70539a63a1d99a53094c9a3a2cdd9a0987eb99eba47299e8769b99d39a8b99c2e0bf998ff0809983183b996a544a993a630598d142879876011e97be88cd97bb0c7997acbdb1979656a29757991a9741ea3196dbb838950e478c940ad7a19408121693e0da4193dbdd1893d1fa3b93646bf0928f3749925ff30391bbdcff915194519126458f9117501e9110daea90c31ddf90c20f4b9085ce4d9066cae3902ba840901edd42
  | 7, 10 => 0xb3e0c6e7b398956eb3839ff3b34a013ab2df2d80b2ab3aa7b28eac9cb17be717b14d27d4b11e3baab050b63aafeeef04afc067caaf95b2a8af7d8e39af12edf9ae576259ae42d19aadc0bf04ada54cd5ad977fb2acde037dac93430fac124d99abf99103abb50135ab951a5aab5b74a9ab15b541aafa63baaaa477dfaa98ad1caa95e791a9d072bba9cdad30a9979555a9430d46a8b2df49a84c7657a7e5dc3ea7df69cca70ff54ba6daaecca6d67604a6b97dbba5fe2332a596f8baa56db6dba5131d6fa4d3afe8a4a9a228a49e2640a476667ba46037bda454e127a3120dc9a30fcefea2d4b0bba2d128c4a2b7fc6fa25204a3a23591f7a20951b7a1d88848
  | 7, 11 => 0xc219e298c1e6d52bc19d0f9bc18604b2c1816788c15ab574c148890ac1275bc5c11c134cc05e4836c05b82abc041c7fec03691f8c02a43eebf9eb5febf4c849dbe3befbebe2ad96ebdd6c696bda6d551bd7b3ee4bd67066dbd5007a4bd482c64bcb82618bcaeb2babcab4dd3bc7535f8bc72706dbc62989dbc440992bbacd4a2bb9e36b6bb907fecbb8dba61bb8b5491babe8c3abaa2c51eba4f1eabb9b416a7b9b1511cb99d2edcb98de3f4b966b376b9012b50b8d73c9cb89c9b0fb89a4bd5b82f4b4cb7b1508bb7ae08a2b7abe818b777c4cfb72d5cdeb6aefbcdb690892eb5efae6cb5ece8e1b5c72fceb5a174f8b57b861fb56e394bb537b285b44b4698
  | 7, 12 => 0xd345fb93d339234ed2f06e18d2ca58bcd2bbd396d25a837cd234f3ead22c0c31d2239776d1f036bad1b7081dd1b12bfdd17678aed1561b06d153557bd14c61b5d0e8f49cd0e5aa67d0ddf4f4cf1008b0cebd4ff2ce229952cdd1fc9ccdb5eb8acdb430fbcd97494dcd88ff95cd88a925cd6bcaf0cd3d5fe9ccf54431cc493475cbc0b069cb82671bcb7526edcb503a95c952a32ec909674cc871f6cbc861f688c73bd434c7189132c6db6c58c645018bc639282cc62dc337c627700cc5fce653c5f95e5cc5c6048cc5bcce23c5baed76c5ba0898c59affd8c506b13dc48290e4c463f80ac4484cb1c439c78cc36bd8f8c35ca4d3c345d5f9c26c7280c21db6f2
  | 7, 13 => 0xe453c108e43dce63e43c0982e430f61ee42b15fce3f611aae3e840e8e3d1af63e323df01e2e37376e2e25028e24d3f82e2443485e243d4c0e2269ec9e11b01c6e0f8803fe0cf0ae9e01b008ce0183b01e00f0010dedfcd84debbf3e3de6f68a2dd1950dedd016f4edc8ee90edc8abbcedc3ecb7bdc31a644dc2f9540dc1e7956dc185a64dbc2816ddb8b9fa6db8828b0db608901db5ce44bdb33a2eadb126aabdad63e3adac79d07da559276d9d3ab74d8ab8c6dd85fe81dd7c9d0fdd7547389d74b9fccd6ecf6dfd6cf9d79d6b81969d66adc9dd6076318d5f63ab4d4fca1f7d4b8aee9d4a41cafd463abc8d4467142d4385617d42cda16d409145fd3885ee8
  | 7, 14 => 0xf0efa983f0e367f1f0a226bdf0804fb8eff34a12efdc4a66ef5c6db9eefdf988eeedbd98eeaa9cb3ee9d5c85ee694049ee6744aaee667abeee5db8d9ee5c41c7ee232b98edd4fa86ed828e9eed7f06a7ed6113afed3c9defec953893ec48cf8fec319ce4ebe9a055ebca6b59ebbf6fd7eba62559eb8a2c20eb7388ebeb5b6847eb31f22aead446bdeacb7e44eab87239ea29406fea267ae4e9ca9782e9c7d1f7e9a35f3de9615dc4e8e503bbe8e23e30e8bdf12de835be74e7e1bd1ee7c77049e7afec39e787a246e776ca17e776c717e772088ce73c13c8e65905a8e5fdd998e5eb0704e5b081b9e54b256de500e72fe4c54533e4c4065ce4ae3a4ae482eb0c
  | 7, 15 => 0xfe9888c1fe516ed3fe2600bafdf39789fde618fefdb3b671fd9364acfd8d0b63fd5a7d4ffd0b9529fcef2995fc29c4fafbcc198dfb762a92fb531aaefb48ea22fb3c0fc5fb3647f0fb10c087fa82cad5fa73d564fa5467bafa51a22ffa19b46bfa16eee0f9fde3c6f906bdb1f905cab7f8b10098f86e9ce7f84907b6f7c38884f7aedcd5f7853266f77d9447f766e720f7608baff75ce064f72cb833f727ae49f6be1b59f6650233f642f83df5e4092ef5aa601df5a8419df582b914f53ae9b1f4eb92e3f473714bf4668ef8f40ddffff3e928d1f3d18757f3439351f31cbe89f312f003f2a5904bf29d48ebf25056e8f1fcd940f1e4bf45f16413b5f0f93e04
  | 7, 16 => 0xffe59068ffa51c9eff72d936ff7013abff6babe3ff27f417fed01455feb05e48fe9edf05
  | 8, 0 => 0x182316f117d0b1b81795e897165c071913f182571398ef50133beb4813172ba7127e0843120700081203cd3d11f56dd811aa665d113370610fd78a7a0fccaf800f597a970f3fa5900f3ad1d20f0eb80d0ebc67fb0e5d0d590e5a47ce0e0815b50dd52f760dcb36fc0dc84fe20d82bce40ce9471e0c96cc030c773f860c0d30c80adca4e30ab35a530a7b81a90a7084620a6e173a0a39349c0a332f51089092cb0833f08107db97c8074f616d074f5184072b4421069910f8068a022605dedabf05576b58053879fc04d9263804c063540449746d03c5ab72030b9f2e02aad2c5029f3d0302364b0c01dbcf08012c952500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3674907335a63ddb35758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f3281b02f32624d2e321af59831f62cad31cd2cc231a908832f2d3de32f2a78582ee480802e5e87332d964cd22d616a342b7606152b0034712adb030f2a7f57d22a709c152a4383fa29c1469029bd37e2298a64c92946da27292cd5a027700177264ef7d72629e4ba25c7729b254a64ef24ebbc022406283b23771c9923511c7e2337f35b22a83ace224ab5592192b39b216a7a5e20fe59dd20413c611f6c42e51f598dcd1f54e0291f521a9e1dedaf2f1d4bb7dd1d48f2521cb620801c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d18d249fc
  | 8, 2 => 0x4eca5aec4d4d1ae64d0926484c3413564c197ce34beff0934b8bd0864b68370a4ad6c4c94982a83a493fdda9490f85aa48729a8747fcc98a47fa03ff47aa86504732c7a1465f8381460f7327455186bb4518904744cc331244bce07c4424224d43ef3faf43007ac44273a13c423154884127055141063c8740fbaa514073ed75407127ea404f1c0b403b100f3ff68f7c3f565a033f22939f3ef803273ebff62d3e95daab3e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c5548163bef7fd43b7a38d33b772aa23ac240543a93fdb63a5d6d8d3a4da21a3a4adc8f39def1f939b5888338e13390378e462f37839df3375cae6736b8da2f
  | 8, 3 => 0x6c2af9786c21c35c6be756ea6bdfc9916bd100ab6ad2bbe86a43e06669dfb634696c7d4d689a8b93687be4eb686b79bd67f995c067f6d03567c38335670c27f966a83bea668492776673a3f365ac0cb8659bd6d4658d4dec64fe0ced63e0daa3632cf89861ea5a3f611f4c95610435b360e283725faa0f485f0070025ec4e5225d9313835d2be6265c99a7b05c0969285b642e405a07587a59e10fc75985c237583fe4dd57fe302e5709eed657071c385701c2f056fefd6556f6dacc5682191155b0691a55802c5955432b30551bf51d54e7127f54b439e8547a381d53af9a6d520cb6185169f3c25146eedb4fb656414f3dc68f4f23b3f54ee79c974ecd2077
  | 8, 4 => 0x848e7339847d64f584515c6283f51b85838f11738338b34d82d244e082af41db81c436db8166b8128160916380bf2f298059a2527fd0a08c7fc58d287f3218677e6dab6a7e1a41d17ddf8e827d7af2fe7cd1c3137cc8d37b7c5139427c29ac4f7b2665c67b0410d47a73dcc57a72d5957a32246e79eed83c79eac4a479925e6377e7dc9d77039448769239d8767fbeac75a3384475835276757c98e975001a6b74b531aa7433b9e773f2d57473a4ea0872de8bd972973ea37265fc27724be98d722f1a6071ed8a39716e180b706ee5426ff842d26fe334a96fdeeb236fc605806f18262b6efb5b9c6ecdba586def1a866d9071996caaddd26c3fb0cc6c3b3fd8
  | 8, 5 => 0x9fe86e8d9f796eda9f7083209f665d639ed6f20d9ea809f79e6b37349d9b0b2d9d88b8ae9c2db8489c0081ff9a64342499eba47299d191d899601a5b98a02c33988a940b971b0b0c969dce7695cf9faa95a5e4029575775e94964da39430861d93ed392e92e93b1e9258643392239134920fb90a920cf37f91b43b41916cbbed9117501e90bff9e990bdf752904481bd8faf63b68fac9e2b8f532f108f07ff298ed83cbc8dbb17a38d8d8c8c8d6ad0bf8d6196138d217f1f8c564a1f8b44b64e8af104c38aebb8cd8abc432d8a1e349e897f98c8896c6154891d8b7388f3d1a288d9bf0887eccaff879cb8be878f7c00878bfb77866a8faf85a5fba685096e75
  | 8, 6 => 0xbf932072beaa9bedbea0b357be46a967be447e4cbe3cff8dbcb2b5c1bc493651bc1bf5eebbe65413bb57e24fba5dd02cba193071ba0ff7aaba0fad65ba0d321fb9a9397fb917cd8fb8d96746b89cf869b883a0bab87c35b6b873dd03b6d8d75bb68da774b6074455b5f3d32ab428e0a8b4005fd8b29d1a79b2716118b074c118afe6373aaf18598aaec60e88ae13f666ade478c5ada8e087ada2c284acd12ef0ac905a35ac0707d9ac03c689ab24231eaa57ed2ba8b166afa854886da8249728a7b6a8d1a7a52599a787170ba7325707a6c36e48a641cd3da5e1048ba595d4a4a445f1fca4219285a390573ea381d7eaa2ac0e11a2801d8da1b7ccb9a1798e48
  | 8, 7 => 0xe6dd75bfe646e807e642a797e5b9d19ce4f1973be2b31bb3e1daa23be079795be052c65fdd4e61d9dc400327da3e4308d9ce1a0cd8d3cd99d8a178c2d88972f7d886ad6cd85ec19bd7202886d5785759d56a2110d4faffb6d4a70246d4a43cbbd4029aa7d3803890d3261dd9d2cc32a8d12c9509d0a04b2ccf3c511ccf2bfc21cf1e1ca8cd75390ecd087d4bccf611f9ccc2315bccaea0ebcb4cccc0cb0bf4d2cb078035caea6e3dcad798a1caada87dca61dc07c9eba3e0c8200e9bc7b2b977c6ff1725c6ac745fc6961c3bc5d12534c5abd254c520b378c4724e40c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc23db30dc1c961a3c1a17268bffa6377
  | 8, 8 => 0xff4ee851ff1600c5fe02d276fcd07d12fb7f6cb6fa8ae9a3f9cf5244f7e6f7f4f7cf37def7cc7253f7965a78f76ac41ff6b1a46cf60d202bf4ea3e47f4d53b27f4c26ffbf4a87c20f4985f28f3481209f2d2750bf2cdd8a2f1714c2bf110d2ecf0fd7c3cf0fa02bdf0f93e04f0ec9208f0cb414af0c94cbff09d6ea6efced22eee7ae469ed407379ec49cb77ec02065ceb937f53e9c11186e955a311e90c618ae7b46f4be7484ecae6e03b4a
  | 9, 0 => 0xebbf6fd7dac79d07d292fa8ecbc2a3a1c439c78cbe137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3908aa286020043084400c0400e4a1880180801cc40500301003906a9a86020047095250c0400eca002a1808010c4000a301000006a8a8402000590c400c040086310829808010c6010530100190ca1926020021118200c0400000322a1008010c4608030100000000000000000115150804008630086980801c54310030100218ca20a602003050c400c04004210009180800000010c102eca18800a88020027019150c06184223040200a81d940054401000b2421006020043100150c040000000200804309c16500401
  | 1 => 0x90a84020043084200c040064a1880180800414310030100000400a84020043085400c04000b10840180801014310030100000070a8402007550c400c040080034861808000016080201002188000c602004350c400c04006e12a4a1808010943100301000aa42100602000010c15080400002002a1008005943100301000000b0a84020027041100c040086034801808009c1650030100210ca2126020071081200c0400000142a1008010c155003010023860980602000000215080400e0a1880180800c543100301
  | 2 => 0xb2004020000016038804000013001100800004140a20100000000000040000101400804000021284100800004600e20100000620144020000000000004000010003100801d9431003010022a862006020000041200804004203440180800001501220100218822006020043114150c0400e221880180800842000e3010020a86200602003650c400c040086188801808010c16500301000008622840200001004508040042300429808010c42084301002380c9a86020021484200c0400000aa2a100800d543100301
  | 3 => 0xd100402000018045480400001b209100800004308020100000860244020000100048804000003486100800000181220100000050244020000104028804000002c40100800006211520100000ca212402000010d430804000021a09100800003550c201000006aa0040200000d5350804000000409100800004100220100000c222a4020000059038804000020a861008000042412201000004001c402000018432480400003188a900800004000e201000006c9004020000180434804000021880100800000590c201
  | 4 => 0x608044020000101200804000003205100800000590420100000841084020000115028804000010a071008000060095201000004c02a4020000115008804000020207100800000180e2010000040024402000010c420804000010a0310080000460c9201000008c1824020000016414804000010a4210080000058c4201000008080c402000001904880400002306a90080000650c9201000008aa284020000098018804000001c091008000046015201000000b02440200000c53108040000218031008000040006201
  | 5 => 0x2a9084020000184354804000030a861008000021080201000000b22a40200000d501880400001924010080000460802010000000024202000010c410804000020880100800004505420100000c62124020000180214804000002c03100800006010920100000c22184020000000150404000019207100800001040e20100000c620a402000010540080400001b28010080000430c42010000062200402000008520080400003120b100800003040a201000002ca0040200000004504040000192031008000010406201
  | 6 => 0xc41aa40200000c500880400000000308080000210022010000060a1840200000c140080400001b205100800001641220100000c01aa4020000019350804000021805100800003241220100000208244020000000038404000022a86100800004550020100000860044020000118008804000002c05100800000080a201000006a9004020000059028804000032882900800000580220100000c202c4020000059200804000010a0910080000058c120100000c221240200000d50388040000300829008000040412201
  | 7 => 0x6080c4020000105048804000022a071008000031012201000000b0aa4020000098104804000030064900800000001610100000c082c4020000115018804000023240100800004000a201000000b18a402000018c0588040000208401008000005884201000000a82840200001190388040000208071008000041480201000006098040200000c4200804000031082900800001540a20100000c282c4020000055008804000020a07100800003100e201000006281440200000d50488040000108051008000041406201
  | 8 => 0x501c40200001182548040000182091008000020094201000000101c4020000006028804000022a091008000000806201000000d2004020000194018804000012a4a100800004340a2010000084814402000010d0088040000182401008000043055201000002aa004020000000200404000019264100800004240220100000c0a184020000104048804000022a40100800003150c2010000062a0040200001190288040000182071008000043084201000004220040200001894308040000082201008000063101201
  | 9 => 0x6a81440200000d500880400000aa091008000005885201000000b20240200000c5048804000010809100800003240a201000002081440200000c90088040000082011008000015480201000004281440200000850088040000202051008000031480201000002a81c4020000101008804000021a8010080000154062010000084a184020000109400804000018a07100800002100e201000004090040200000c501880400001b00a900800002000a2010000082a0840200000164348040000218071008000005909201
  | 10 => 0x14202000000021040400000008688080000000c810100000000042020000000404404000000082080800000010c1010000082804402000000035040400001880110080000640162010000064a1840200000c9400804000021820900800001050020100000c882c402000018d058804000002c6a90080000434802010000084900402000010c214804000010a80100800004340e2010000080a184020000109038804000002c649008000005841201000006c12a402000010d018804000032a861008000042406201
  | 11 => 0x18a2020000000250404000000062080800000001410100000000aa202000000042040400000004088080000001051010000000192202000000035440400000000a8808000000040101000000010a202000000030440400000004a8808000000041101000000021220200000004544040000000600808000000100101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe06028100201000040201018080200
  | 6, 0 => 0x403c101b0a02034190a860101708058100b0a83c281309044200f07034180b050201208
  | 6, 1 => 0xa82c520f140041e18138504c0b128903e101188842160a8501e0f1007c3c1d04040380b
  | 6, 2 => 0x408c2c23010201e290c0c81a15118c4602f170b410080e08c2a2c040602c0807820562a
  | 6, 3 => 0x40a4740f0e0e47033040dc6c29088201e350b03438230d8701e35148182c340983c3033
  | 6, 4 => 0x218d40c331410882330683c6a06041004e3f0683c2c08078cc103e0e0f478011a8181a3b
  | 6, 5 => 0x2983ca408059201e0f008501851280409e0127004064d2612c94491a820904723114880f
  | 6, 6 => 0xa814
  | 7, 0 => 0x35958d469009a0ce6632990b6562b18c1e5631184c05f2d978ba5c2d968b2582b958ac55
  | 7, 1 => 0x3e03cf67a1f83cac5b3c9e02277239d8c2753a158c25b2d9cce471381bc1e6e36804d85b
  | 7, 2 => 0x3c194c88b451d1125d2b2201e872c9590c562b1590a5b42105068240a00ac7f309f8107d
  | 7, 3 => 0x7a69327c4c1a4f297309b92c5b04215029539959289349245200f4783d1c5b3f235185b
  | 7, 4 => 0x30a90b6892b28d44a1501acb68a309f9265b4fa78f67a2d96caa5b2b23d3a7441a713656
  | 7, 5 => 0x231a4ac0f2b16c10660796d048a56ab1565b079a554a93e23d10565429c1067531e54a5b
  | 7, 6 => 0x3d9e8a4b65a96c1e083a159685b3f96d665659251247d2d96d0aab4796d62b057ab8ac47
  | 7, 7 => 0x7b08c25660a2180692a95956bf3c1597c415e83c1e5643af0c2bb3f03d745e2b2e570b7
  | 7, 8 => 0x6516d92080428d28922d98530563ea3d90c73db192e673716d0e8562a34eac448228b6c3
  | 7, 9 => 0x2d955aad407b4d12d22b304ccd1681fd14933eb3cc29d2d91c1e0f3096d9c5666b31965b
  | 7, 10 => 0x31370b6835e958b6b004325b6da6c96db0670796cb6785e2ad24652b16dae876b004ac0f
  | 7, 11 => 0x7b94ac5b4e905c80f2db0dc65b71320fe5b2b384b67d5c261c05b6fb788e97373752085
  | 7, 12 => 0x782156eb751f4b6562b3a5d0562396c1e893c35cb2e7302c9205661a29cc9360a1d9a5b
  | 7, 13 => 0x2fb3cac0f2d83cb6ef5737d667358260ac015bb38b6972b3b81ecc2d9b8fa8576b25d856
  | 7, 14 => 0x55be1eef660904020f30bd5125b0783cace96abd1e6f2450201ed649bc4c2f05c1c93a60
  | 7, 15 => 0x5c16cb65b6703c02cc80c01fec82b021925b7f16cacfd3ebf1605b0796df65b7d3e5209d
  | 7, 16 => 0x2b159d6908595986602fb59d2c18503c1e566b968ad09594220f068296e090366c08b65b
  | 7, 17 => 0x11158b6ce5f330acef6483dbe612dab8c3138916cb7113ec421f0e86b74ac612b15a1856
  | 7, 18 => 0x30ac630eb8bc599a568a83dac5b2db55e80f640941e0f0403ce4565bc50ace72b16d9e5b
  | 7, 19 => 0x80c71025e8d959d6fa07b28ac5b8d439788d74b48c20f7d35cacb27c958fad22b4653ab3
  | 7, 20 => 0x7a180be2b2db34b6753903cb72267822425607b21de5b6f96c1f2000c7d7c0f044781f1d
  | 7, 21 => 0x2d9b6505b5896cb7272b4013a7f933ae4a563e16e1a5b74984b6d207b5e48b251c8cb6d5
  | 7, 22 => 0x8bb55e86b8a96c1e7296958ac62919c96e5e07b3cb52c3b9601e0f95ca8b6ef94b7cc25b
  | 7, 23 => 0x2dcc822772b1d53b312d980bf1a2b2f0ac66983e9066d7ccbc1f2e59af4c22e16c617856
  | 7, 24 => 0x2b194c8560797560596a984fa084115a691f5f4cd02f84016d1a72809ecac6167c72471b
  | 7, 25 => 0x5998630823c98673172d96c1f389b980bf15869cc1e0f9248e6c5b2b4d5100f2da0c1eb7
  | 7, 26 => 0x9e97a786b044019a562d158b11c8d984acc841cee34bc2dac4b6c37d49cc3003e4e9f25b
  | 7, 27 => 0x2daccc2616e9a630568b83c1e568a99a805b9f9b4f67a3083cb60f9f180c51f2b004b656
  | 7, 28 => 0x93c02385b3d9ea8e5a8da0902803a15a8d1a5e16e1b452dd12865ba13ea48f908d04ee75
  | 7, 29 => 0x2b162968865184c20f30994c94a1bd24ac412daf23ebe5703d62892ec04c256a4164fc56
  | 7, 30 => 0x4a249ce653e1b4b63ba6a3e48792dc8cc25b0095a987346822386257228b65e3483cb4f8
  | 7, 31 => 0x6e820b7562b16cacb1aa984ad278015822563b958eb5441d4ea551a815a9e0f694369c5b
  | 7, 32 => 0x612b205005607d5cd60f
  | 8, 0 => 0xb12dda5617c56ec05b2d83eb6567c34abe0faf158b6dd07d76b95bad16da5592b159bb58
  | 8, 1 => 0x7c57cb60fadd8a1cddb2d801e5baf96eb45b8716cacd22dd62c00f2b56ec8dd6ed8df05b
  | 8, 2 => 0x7c16ebf5a5b959baddac16c1f5b8758ac3675bd7eb16007d62c15e7c55ab60f07d98acd2
  | 8, 3 => 0x2b594ac567c2ddbaf8b543ac4d2b095ac358b05b2bef8addaeb16aadaded2d2b41581eb7
  | 8, 4 => 0xb03495c0fafd58ac5b07d98ac0f2dd7cb76cad3e01f5bb6b741f58b0560ad682dadcad60
  | 8, 5 => 0xb05681f65b25bdba5bac374b70e5bd62c16a2ddc2de0f2b5acacf8ad83edd0e2d9581f58
  | 8, 6 => 0x2b596b1686ec3ac05b5bc39455bac5801f58ab575a4f8add9abed2b603da55c6959ecd58
  | 8, 7 => 0xb4db8b75e695a8b70eafdb0ac0fac582d75fab374ad66b756cac56ad96da45b2b5c56f5d
  | 8, 8 => 0x2ddb0b65bb29581f0e2db76c758ae5a1a5672b03e1d605b83cac5bb7dc96eb72b375a571
  | 8, 9 => 0xac958ac5bb4376e30e87582d4d2b6add6ef82d958ac5b7c34ae16e873741f5f5134ac76c
  | 8, 10 => 0x5ba8ab6f8ac582d35e2d96eb65b2b5b8ad0e5bdaee60f87572e6d2b383cad622dd82de0f
  | 8, 11 => 0xb25c16e0f0796c1f5f2d96eb35c6959ee2b707d8ede562dd7e1cdd2d95ad572ac5821d5f
  | 8, 12 => 0xaf958ac0fb9d8cac0f6ed6ebf0eb8dc9f15bacadc1ef8572bad35e2d83cb76d8716d456b
  | 8, 13 => 0x2d95ac6ddacd7ebc0f87374b75bb7d62db60b9574b6b72b16c1f69af5c1bb5f7c16ed65b
  | 8, 14 => 0xad3e2b6568703eb6a2b683cacf8872b8b65bb8590ac0f7c57ee6d207d9ac85b2dbe1a40f
  | 8, 15 => 0xb0376c95f7c2deb6ae5b96ebadd2b560ad58b016c1e0fb995ab1607c16ee45b2d83eb35f
  | 8, 16 => 0x2b57cb6d22b43abe0f2dd6ebaae2b5c6e6f82d83eb6f80796cb6b76916dbb67afd8ac358
  | 8, 17 => 0x16c1f56b23e0b65b5bd62c0ae
  | 9, 0 => 0xac562b158ac562b158ac562b158ac562b158ac56
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_416 : ∀ i, 416 ≤ i → i < 417 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 417 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1455 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1455 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 789 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 784 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 789 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split z8_544 (range_split z8_560 z8_576)))) (range_split (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672))) (range_split (range_split z8_688 (range_split z8_704 z8_720)) (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 46 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 46 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282285865577584598822245040786505728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101522__k11_aux

theorem PEqualNP.Outside.V_meta_101522__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285865577584598822245040786505728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285865577584598822245040786505728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101522__k11_aux.upper, PEqualNP.Outside.V_meta_101522__k11_aux.lower⟩
