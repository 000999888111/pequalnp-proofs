import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95946__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x757077757577777075707775757777707570777575777770757077757577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1555377715553777575777775757777715553777155537775757777757577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x577057737773777077707777777777705770577377737770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x55505ff5555ffff0f5f0fff5f5fffff055505ff5555ffff0f5f0fff5f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x555057715553777075707775757777705550577155537770757077757577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 29, 60, 31, 62, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 28, 28, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb2ffe054
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ff00ff00ff00ff00ffff0000ffff0000ff00ff0000000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff401480fd0fca7f07f83ffc041ffe208fd0fca5005202beabf9eb5f9cd65d65e5ae5ddcbdcf6bfef7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe000000f80f807f07f83ffc001ffe000f80f8000000001e01f9e31f9cc64c6164a6148c0cc720c672d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (78, 14), (19, 17), (21, 17), (81, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (89, 25), (27, 26), (29, 28), (31, 30), (94, 30), (67, 65), (81, 65), (67, 66), (71, 69), (85, 69), (71, 70), (78, 70), (75, 73), (89, 73), (75, 74), (78, 74), (78, 76), (79, 77), (93, 77), (81, 80), (83, 82), (85, 84), (87, 86), (94, 86), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 15, 29, 15, 78, 19, 21, 81, 19, 21, 23, 27, 29, 89, 27, 29, 31, 94, 67, 81, 67, 71, 85, 71, 78, 75, 89, 75, 78, 78, 79, 93, 81, 83, 85, 87, 94, 89, 91, 94, 93, 94]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 13, 13, 14, 14, 17, 17, 17, 18, 20, 22, 25, 25, 25, 26, 28, 30, 30, 65, 65, 66, 69, 69, 70, 70, 73, 73, 74, 74, 76, 77, 77, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 3
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6fac0c4925d9ea5115e62e00
  | 6, 0 => 0xfe90c564dc0183aab6d73b30981c673a8aed6415755dd7705ced9cb05364a21328ca70c62045feb61e6d6962
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0aaaa888800000000aaaa8888ffff000000000000ffff0000f0a0f0a000000000f0a0f0a0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffffcccc00000000ffffcccc00ff00ff0000000000ff00ffffaaffaa00000000ffaaffaaff00ff000000000000000000aaaa000000000000aaaa00000f0f0f0f000000000f0f0f0fcc00cc0000000000cc00cc00cc88cc8800000000cc88cc88
  | 0, 2 => 0x3333333300000000333333330000ffff000000000000ffff555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10c80814e61140a4188205
  | 6, 0, 0 => 0x8730640621cc20818e610620621cc28019e73082062184170188d308206218410318e610560621c41501886124206
  | 7, 0, 0 => 0x87308206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc3fc0fe07e0e73c78e5979c5bf3bf7ffbffffe112fff908e73c78e5979cb69eedd34ef75bf3bf7ffbffffffff882400
  | 0, 1 => 0xffffffffffff03c03f01f81ffffffffffffffc3fc08804005be1127ff90818c3871a6863b41ec0d206e0b69eedd34ef7
  | 0, 2 => 0x4961122cb108001eed0006f7a40c40800400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83f80fe07e0c73878e1879c0000000e3800ffc000fff800c03818e0078c368664d1465200319b0e39adffffff000000
  | 0, 1 => 0xffc664fffe5207c07f01f81ff83f9bfe3fedf83f800000000000000e380038c7871e7863300600d00640300600d00640
  | 0, 2 => 0xc9799b2eb9ad003fff0007ffffce64f1c652
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (78, 14), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (105, 41), (43, 42), (46, 42), (67, 65), (67, 66), (71, 69), (71, 70), (78, 70), (75, 73), (105, 73), (75, 74), (78, 74), (78, 76), (108, 76), (79, 77), (109, 77), (99, 97), (105, 97), (99, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (105, 104), (108, 104), (107, 106), (110, 106)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 46, 78, 35, 35, 44, 39, 45, 39, 46, 44, 43, 45, 105, 43, 46, 67, 67, 71, 71, 78, 75, 105, 75, 78, 78, 108, 79, 109, 99, 105, 99, 108, 103, 109, 103, 110, 105, 108, 107, 110]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 33, 34, 36, 37, 37, 38, 38, 40, 41, 41, 41, 42, 42, 65, 66, 69, 70, 70, 73, 73, 74, 74, 76, 76, 77, 77, 97, 97, 98, 100, 101, 101, 102, 102, 104, 104, 106, 106]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x826c1aec4bf5598f
  | 6, 0 => 0xb0028674a3f1d65785fa10ad8166842f4f834f502c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0fff00000000000000ff0000000000ffff0000ffff0000000000000000ffff000000000000ffff00000000f0000000f0000000f0000000f000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaff000000ff000000000000000000
  | 0, 1 => 0x55550000555500005555000055550000000000000000ffff0000fffff0f00000f0f00000f0f00000f0f000ff000000ff000000ff000000ffff000000ff000000ff000000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x632155432105
  | 6, 0, 0 => 0x48a2c56b48a21686a215648a215648a21064a219564821756
  | 7, 0, 0 => 0x48a2156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x507071b40c0cfeaa881fd4540ffffff9002003ffe881fff540aa8f884b53f0335577f96bebf577c77bceceffeabfe0400800
  | 0, 1 => 0x2a20e210c4c400000006ffdffebe3e392fcfcc05500780ac03feabfe1fd4ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf070f1fe0c0cfc00001f80000ffffff8000003ffc001fff000000f000003f03310335862e2a033c329c64657c03fc0000000
  | 0, 1 => 0x3f30f358e6e6a0000007fffffc3e3c3807cfcc0ff00f81fc03fc03fc1f80ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 5), (44, 12), (29, 13), (45, 13), (21, 17), (81, 17), (21, 20), (29, 25), (89, 25), (29, 28), (60, 28), (44, 36), (45, 37), (53, 37), (44, 40), (45, 41), (105, 41), (53, 49), (113, 49), (53, 52), (60, 52), (60, 56), (61, 57), (121, 57), (81, 65), (85, 69), (89, 73), (105, 73), (108, 76), (93, 77), (109, 77), (81, 80), (85, 84), (89, 88), (93, 92), (124, 92), (105, 97), (113, 97), (108, 100), (109, 101), (117, 101), (105, 104), (108, 104), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [21, 44, 29, 45, 21, 81, 21, 29, 89, 29, 60, 44, 45, 53, 44, 45, 105, 53, 113, 53, 60, 60, 61, 121, 81, 85, 89, 105, 108, 93, 109, 81, 85, 89, 93, 124, 105, 113, 108, 109, 117, 105, 108, 113, 117, 124, 121, 124]
def r2sG : List Nat := [5, 12, 13, 13, 17, 17, 20, 25, 25, 28, 28, 36, 37, 37, 40, 41, 41, 49, 49, 52, 52, 56, 57, 57, 65, 69, 73, 73, 76, 77, 77, 80, 84, 88, 92, 92, 97, 97, 100, 101, 101, 104, 104, 112, 116, 116, 120, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x31a45350
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc033330000333300003333000033330000cc00cc0000000000cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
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
  | 0, 0 => 0xfff858fffc0ae6de7cf1df8ef92fa7fe27f5e6d858f1dc0ab5cd727afedf5bb7efcfb3fdffffff850120
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800c60e7ce1c78ef80f80fe07f0c60000e1c00031cd72183e4f01b06fc7b1bdffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (78, 14), (19, 17), (21, 17), (81, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (89, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (94, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (105, 41), (43, 42), (46, 42), (51, 49), (53, 49), (113, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (121, 57), (59, 58), (62, 58), (67, 65), (81, 65), (67, 66), (71, 69), (85, 69), (71, 70), (78, 70), (75, 73), (89, 73), (105, 73), (75, 74), (78, 74), (78, 76), (108, 76), (79, 77), (93, 77), (109, 77), (81, 80), (83, 82), (85, 84), (87, 86), (94, 86), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92), (124, 92), (99, 97), (105, 97), (113, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (105, 104), (108, 104), (107, 106), (110, 106), (113, 112), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 78, 19, 21, 81, 19, 21, 23, 27, 29, 89, 27, 29, 60, 31, 62, 94, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 105, 43, 46, 51, 53, 113, 51, 53, 60, 55, 62, 60, 59, 61, 121, 59, 62, 67, 81, 67, 71, 85, 71, 78, 75, 89, 105, 75, 78, 78, 108, 79, 93, 109, 81, 83, 85, 87, 94, 89, 91, 94, 93, 94, 124, 99, 105, 113, 99, 108, 103, 109, 117, 103, 110, 105, 108, 107, 110, 113, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 14, 17, 17, 17, 18, 20, 22, 25, 25, 25, 26, 28, 28, 30, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 41, 42, 42, 49, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 57, 58, 58, 65, 65, 66, 69, 69, 70, 70, 73, 73, 73, 74, 74, 76, 76, 77, 77, 77, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 92, 97, 97, 97, 98, 100, 101, 101, 101, 102, 102, 104, 104, 106, 106, 112, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 107
  | 7 => 951
  | 8 => 729
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc732aaf4b3e6bd649cb06aed8e75137f2fd34695
  | 6, 0 => 0xa3eca664a179e9f59e5e57ea9d3d781a9adb905f983fad1a97b8836897193ea0968b3113955f949e9322b2b58b72df238759aab9854dd73b7d1a2bd37603622c7512d0fe6c96fe9966d77990642d384f5e94a4ea5e5ba72b5d5ceff95a2145a25a1ebaf9592fdd48591270ca58d98695564b8a3754639ca44a53991347cd9aac441762854301f436402999ae3c55398938e711a037e1ea7f35e0485635b0503c3541ce8a3484130f30d6b87e2f9c7af22c0753bf2b2e440629e15c9d2908a80c275e69d9249fff3d22bf15e421612384187fb42f133958aa10f059291099d8890f2f677b0e89ccdf0cc520e30a445cc1084f36f204915f0f03eb20ac01cb9008
  | 6, 1 => 0xfbaa4129fae1a6b0f82302fbf40df1f0f0822416f0026354ee246063ed9927a0eacccb9de9e7ab8de9233dafdde09f94ddccf6ebdc91742fda555b0bda34963dd66085abd457632fd26ab654d12d4ba0cf919f7dc2eca9b4c2b6ff08c198e9fac001035dbea0fda8be337917b96108cfb6aed3f5b6a7fef7b2b15729b1c02771b068704fb065a63aae7682b6ae597043adf4fb33acf163eeabbd38c6a912348da9027dc4a8a1c453a4c1b79e
  | 7, 0 => 0xe150fb00dba4b770d883b0a0d5bd43e0d48885a0d3120af0cbde4070c7135af0c51f0e90c50b1400c110c300bfe39940b7620ce0af0cca80a9095fc0a6e173a0a35e04f09ec8617097f32020975d7d209380fd40891d3ec0863fbfc0800c97f0800b76107fc5a4d07e9ea7007c91ea00752c675073a9fcc072f7f9a0706cc2a06e6829306702c4b0657949e061fa530060a6a3f05dfd8d605d95f5205b16ddb05af99e5052f63ab04fe885e04e8aa1304c274a204bc7839048eb4260484cc9b0403415804011799040002e003d38b0603d14905031902ed0307533202d6b59702672d600220a7520203915201db18260127e614010daddf00e3454100ddacaa
  | 7, 1 => 0x20a3afea2014f6c61fe8ef321ed7b4ba1ec5cdd51e9ac82f1e99ebb21e853d0e1e3e88b51e2997161dd253aa1d5360ef1d4933371cf51ab41cd4044e1cbdc7791cbc460c1c5b8e121c1b4f211be5404a1be51b771b71e7091b64bb391b5428471b1296781a64ce491a4e79d31a48036e1a2da12c19a372361931313f18de9e0718386f321827dd8518017b2e17f2add517858bd8169401cb166030cc164c7bca1556814514e9bf22146ac20b143be736137358351315221412e2719812d5a05c127d7552127a8f3b1268587c125a7a5512378f8012373fbc122f385d1129c2641121d6d510ffd7920fa26a3a0f370a1d0eff823a0ee56b980eccf1400e6fa2b5
  | 7, 2 => 0x31843197314a67ef312a5653311d981430e893b330c1874830a7b316307d7e7c2ffe65202f2ce4cc2eaadba52ea2529b2e67ae092df7d7e62cc663a72c6d3bcb2c5edd722c4f33532bbf38c12b8f499a2b7caa832b2a32d72a95d5372a4c4b222a30658a29e7786d297ecb202977411829689b0729410d6e2907954e28e7344628c0ad3028ab0abf2871bbbb27953eed2771ba3f275e829b274327e326eefae126b2557d26766aaf26089d15258bd4d2254d36b0252bac0a2504c39c24fa888324e17dcf2460eddc241b425323f4142323daaaca23bc22c322b6e41b2279f7902277646122646c6f224dfb562248d61a22296db4213bbbe82119934a20d44a15
  | 7, 3 => 0x42aa1d8c429ca7b4428bfec1421dfd1941b9896e41597799413538524128b858407c88213fe220ef3fdd73f33fbe81843eb2c0243eab433c3e86484a3e4485aa3df43b073dd970733dc5e4f53d57ec1e3d46296d3cc098e13c228b473c1464d73bfe44923bf207ad3bdd40a63bd335423bd1da953bce382f3abc37543a80218a3a236c593a22559e39c92dc2398c096639529d45391b2ab8386169bc383f92aa382a07893820ffcc380b670e38095fd837a83d1936d8b6693643263d3632c9c43601a23235c7f319358c2a0f35001e8d34fd8f94349f19da3465f9fa335a973e335465c832f7a62632ee31cb32a63d7232836293328181fc3263c0e531bcdfd3
  | 7, 4 => 0x573ac32c56fee7b2566cd1dc563dab785624a44d55cf86e755a30f0d53fe502253e2c52953be1ef9531b31dc52b0354c51ea315c51d60f3151b4b419519db60551991d10519206525143c95d51052cb45046531d501468924fe7f0b84fdeef984f95f2914f4815b24e8732a74e84aa4f4e6690584e1cfbd54deb8f024dc7df584d9f7b7d4d25fd534ca853ad4c50723b4bdc7fa84ba1a81c4af02cde4ae7bf164ae2dcfb4ac5b9a74a5f063f4a47ad5a4982a83a48eba98648e1b98148d1af4748ce570648a0f85a48471d16483af84e477ff63c45f2502c452b12f544e74dc144b7ce15449cab7f446036eb442d492343c39038434123f742e81c0642e5da05
  | 7, 5 => 0x67dc0ae867daed8f679e922067864cbb6785f0ee676adaf16760805466cac7ce662f67c7660b6b3d65dcf01b65a1aa9e64e4a61b64b2fce3647e4f74645d12ab644ccdc16421a20f638c302e62f9466b62e9a1cf629bae856289c89c614df1f160b4ef9f60504ce85ff78f175fe8db155fad65a15f9523c05f57bf115e8fdea55e2745f25e0501665df0bbc85da43b845d81b6995d4d318a5d3e28165d19a6835c09abb45bf685265bf3cfaa5bc1c96e5bc0aead5b6f40065b5bdba75b4b4ee95af9d14a5a968c415a25d2055a0761a259ff99ab59b96e7759718cb4595a79c259485807593f69f958d65031583ecef257f32f075795859a577cac465744d1d6
  | 7, 6 => 0x793b9700784384be78324c6677eceea5779110357791050e7787a428775423aa773e98897736e83d77138d0b76c17edd76ba1dcf768497d9766e91d47656a3a87655c9c175ae762f75904a587570a549746f70fc73fad5ba73b3646573812824737fd95e7334eee972fd9c9572edbd66725cb801722e46e5721c273a71f0a60171d572e171c8eb3f71b92bee7197f3937125419471020874708c04e0705a60a2703ee7537001187e6fd435046fc758ec6fa0a9fd6f0d8bb36ef9a8326e7d88a06e11022a6df643806d416b106cffb01d6cc268496c8a5b1b6bfcd44d6bebd09c6bdbbe3f6b9178b06af397156a31dc946a1c891469c458036983ba1368afb552
  | 7, 7 => 0x893753b288db1f0e883581158822531b87e6404787d8ba97875cc5a7875bae168694873c868e9052868c7997862eae2a85a3ed9584e3961f84b54a5f8496e31e83d55b4e83c1538f83c05f4483b3d10983b2959f8395fa1283631c428341da2383289b248323c83582af60f182483f6782159b1281f99a16817046578159c9f08122161680f6a1f780980f6f805cd3f8802d20f97f6643967f4c97f87f496bc37f480f877f0d5c5f7ec11d037e738c597e0913087e01dd267dec23c97dc6b32f7d9ad94a7d76a3a57d4c2e8a7d30faa97cf9b6de7c792acd7c5fa1537b227e697ae2c92f7a9b39497a0cf46879fa29a779e783ce79a807f87959983a7951cb48
  | 7, 8 => 0x9ca0039b9c542b6c9c2f45089c1267809bfd82819bcbe6119bc095f69ae02e349a9f79e19a5ff7cf9a5a1d33993a630598ee363e98b737d6981a7b3297ed280797ed1a82979656a29736a2a59687521c965daa89960465df9575994b95738f3a94b7a00d94b41c9b941fa07893b1bee3938c4e49936476a792fd555e91b2561391945fd991853520915a402890f1ec0990cc33c78ff1716e8f9568fc8f5456ba8f156fc48e4c0b0f8e4a8ecf8deb1aab8dc7c2078dbe28a78da15e9c8d8912f08cc2358d8c939ae38c4fa5918c384a368bee618c8bc0f1b58bb7e9f88b6504ff8b21d3018a1f905889da4aa789bb934a8973e9a489717e80895dd5d789457478
  | 7, 9 => 0xae46bcf3ae20b2fbacd979bbacab2d72acab0d94ac564c50ac52b293ac2c6002abf2865eabb4c5b8ab392a54ab1a4f76ab00f988aa3beeb7aa39e027aa1d5a1ca9791b16a9597478a91c87eda8984b13a89574a1a890d603a86871caa7ae4c6fa79cf0cba73b2015a6f7308ba658f42ca658e28ba5df58cea5c41861a5b70c88a4e76e44a412892ba3b835bca3615ec1a36057d6a2d4b0bba29e7d11a1b233d7a17d8512a17cfcbda13bc272a12ecd69a11191f4a0d0ad3ba0801229a02eccb49f4f3b7b9f2dd7079f15fc5a9ef5815a9ed45f539ebf4db09eb96a409e5a14da9e3eed729e3955a29e36c5729dede79d9dbfc3e49d1992669ce38a169cc06a8a
  | 7, 10 => 0xbe6755f2bda6d551bd5d6366bd166e26bcc85856bc6e8374bc458ba9bba2aeeabb360bbabb0381fbbae5cfe9bac04667ba23614bba190668b9aea48ab99cdd83b973da47b934e840b9196897b89a4bd5b8665c48b864182bb85ceb7fb84bc6d0b7e3b7edb7a1f54db78e6097b78cf8c6b73af671b736e016b72be811b6c24fe5b6b87180b6281e0bb5f12616b5d53badb5ceec85b5a4d64fb55bb435b54df68db538a613b50a3e66b404888cb3e015deb39f7f8cb3269d65b2df2d80b2b7c11cb2789a5bb25f9167b17be717b1743c21b1227ec1b11cd10cb105acbcb07fffe4b07dc9feb068704fb03607c1afa095e0af476e04af209550aef5e838ae996afa
  | 7, 11 => 0xd19c3e95d0a7e05ad090a10ad04f8df4cf9b1b1bcf407144cf007eb0cee30d64cee1f6a9cecd8243ceb9b6ddce4fd9a5ce48aed4ce2a00c4cdbd0f34cd88a925cd679067ccf20270cca3d347cc9c318dcc78bb35cc6abd50cc0cfd6ccbc77850cb214f4fcb0631c0cb02c748cad582b5ca9be243ca4bcb1aca0713fec9ed222dc95767d7c945605bc8ec387fc89102e4c85a0578c83e3575c805a124c6d4cfb4c6cb47d6c6af9efbc6a11ed0c62329cec5dd391fc5984299c56630fac53766f3c536760fc3db7f2cc36a7cb0c2d5e48fc2d18c7bc294980ac1ef4465c1d4f210c18604b2c13f36dbc0c99b53c067bbb5c0584cebc04eeaa5c04b40b8bfc77b96
  | 7, 12 => 0xe53031e4e514bc35e5093262e4d4099de4cb9d88e4aee955e4a791c3e329c42fe29675f3e243d4c0e1fe6c04e1843e2ce16a10dee168fa23e16874dae123dac1e0b1fdf5e0921612e056e1e9e04c7110e0277a65dfb3d762df7ae3e8df752a01de7753ceddbde593dda7b50cdd6ea5dadcd2ce94dc8699b5dbfeb944dbfb1c8bdbef145fdbac1957db6cb036db57c61adb2d59dedb15adefda949057d9c529f5d9788f89d8ec12e6d8c49050d860e183d85bfd9ed802c73ed7f295bcd7a7bd11d7a57b10d74b9fccd633f60ad60f97a1d5f4d95dd5f1802ad5723b89d4a27a0dd46da0e1d40d082cd3e51f19d317b4a8d2d5ee1fd2c64fe3d2a0df49d20b26c3
  | 7, 13 => 0xf376fbc5f35e7998f35013a3f319198cf2acc63cf2467e6df2090714f1fdc921f1a5fa19f1910b3ef1750d29f0c94cbff0af8180f09ba2f8f0804fb8f008d9a9efb97255ee9f484bee92d322ee5c41c7ee0defecee0badebeddaa0bcedd6913fedb1d2a7ed555438ecfa02cbecc677c4ecb2d012ec7ab89aec5b0c38ebfefb4eebba789aeba35667eb1c1147eab89a10ea8c4318ea86bbddea4dbb54ea2ec08bea2dcb4aea2c7e8ae9e49872e9d2a346e9819e2ce97b99cce8bdf12de87bdcd7e7f0824ee7e61875e7dad2e7e7bf7392e761d9afe7474c9de74256dbe6e9c486e6a9d267e69c1567e651a75de6036a68e5f53b92e5f51f3ae560b635e549403f
  | 7, 14 => 0xfff47b90ffd52eb8ffcfb59fff7ee44bff71ab92ff15231aff0e5f39fe4105c2fd5c35befd100542fcef2995fcb7da38fc699d43fc45edc6fbb3eaeffbaa49f4fb7b65c8fb763187fb44f4a7fb3a3c78fb0edb59fb0dc49efaa06856fa61d661fa55f4c2fa2269bbf9deadd5f9d0eff8f9882daaf930d5e1f905cab7f8ff485ef8d8aad7f8d4db22f8cf0298f8aa079bf88a6de2f878033ef853768ff7aedcd5f778a92bf75b0d17f732c22ff72e953df6f848edf6d17453f677990ff55246cef50fedf3f4dc82a0f4cad83af4a87c20f49e48d2f481db33f3e928d1
  | 8, 0 => 0x14e4c63814a557e013e03d4013d4756313b9b29913172ba712f6841612d340b4127e08431203cd3d12034bf411f2fca411aa665d11a74fbc10cf47f7100673930ff546020fd78a7a0fc3b1df0f4fc88e0ebf39420e76db430dcb36fc0d82bce40c5d09e50c51f0e90c041ed40bfe0a830a7b81a90a6e173a0a39349c0a1fa6d609de22d109d68ccf09c00ece0933bcb008f35af208ed0ac908e88cc907db97c807c4f17b078c2302072f7f9a06e0688e069910f8068a022605dedabf053879fc04dcbd2404cc466d04c063540449746d03b7b65302c61e3b029f3d0301bc888d01b58339011ae94c00e490f200e34df100ddf2a300cfb35b00a224cf00274461
  | 8, 1 => 0x29bd37e2299a107d298a64c929652ddf29325548292cd5a028e43b1e27c50665277001772753ef9526f7bebc263c19f42629e4ba2617efd525b8ea7e258b0893254a64ef25050bbd24ebbc0224582c8423c8f7f12365b7f722a83ace22646c6f224ab55921cb3646213adaef20d44a15209f6777201c7a391fe8ef321f598dcd1f233dd11ec5cdd51e3e88b51dedaf2f1da88e9b1d62658a1d29cf891cf928861cf51ab41cca14431cb620801c4f9d401c429a3b1b7a5e6c1b5837d81b23c1681afe2ed51a702cc51a69146e1a64ce4919adf71319a1e1161959fc7a194af0fa19056fde18d249fc17beeb92177b98cd166637bb15ecdf7b15d593211526407d
  | 8, 2 => 0x41063c8740fbaa5140c7e70740bb7374404f1c0b3f6bf1183ef803273ea9d6383e95daab3e70b6583d5b38783d421e443c82caf53c5a87423c1a0eb13bef7fd43ac240543a93fdb63a5d6d8d39dce9fb3958a0f3394f079338e1339038b598033820ffcc379bce5137839df3375cae673758d8c13688c79736703f8936650291360b263135758c3a353ad8eb351f28e734fd8f943415ef4933c6600132f7a62632a656e631cd2cc231aa0186316461b03157935130f503c130ef0df92f91b0f82efa42272eefab222ee480802ecb0af82eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2d0125432b7606152b1fd4852adb030f2a55399d2a4383fa
  | 8, 3 => 0x5c7df38a5c4f4d0e5c09abb45b642e405b104e755ad971495abc8ed05ab1743c5a6b94de5a659f515a3189ca58afec95586cdc5d580d2cd35783654a56f6dacc56e4d51855cccda35522ea09547a381d53064a7252f4ce4052d9dbb352c743405169f3c250a5f51e4fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984e8732a74e1079c34c8095824c197ce34beff0934aa803464a3e12424999d4f84982a83a47aa86504747e7a84729fcca4719203d467d24f3466ebc01465f8381460f73274553225e455186bb454ab35b44fac76444e8ce4a44df8fea44bce07c43cc3180439fc80d4328eb014210a9cf419325d2416b83fa4129e34b4123d2d4
  | 8, 4 => 0x6fe334a96fd1ee616f96aa0c6efb5b9c6e4fad386def1a866ddf9bf86ddf391b6ce1db266ccba2d86c5cbeca6c5c61f96c3fb0cc6c2af9786bdfc9916bc50eb06b1be9d66aad1ab56aa615616a7dfc4669c6793a69a26866698745fb696c7d4d68aea17d686b79bd67fd978d67c38335670c27f966ef426166a00faf668492776673a3f365a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185644ccdc1640b0b2163edca6b639ff5ea632cf89862d211796256236e61c4ca0961aab76f615fcb71611f4c9560de9ed7602335375fe8db155fbbd8765f0070025ec4e5225e76f40d5e48a0085e10b92b5df314645d6ec2905d220a4f5cf92bd1
  | 8, 5 => 0x85618e778552cf1785096e7584a4eb09847d64f584554d6184515c628379858d831e33548315e72a82912c538245fc6c81a96b4a81825f1680bf2f2980761e008059a2527fd0a08c7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e0554697df89e587dbe67387c5139427c0430ef7be06ce07b6994847b560a617b4f81ea7b4b0c7d7b34b1e67b0689127b0410d47a72d5957a4a86af7a0189a879eac4a4796de2c7789c2ad6781bbe88775fe21d7703944876ce8273763302ef75ae762f75a33844757c98e9757993917506df3b748f851c744b2fc67433b9e773f2d57473d65445739aba4d723243b571a4fca7716e180b6ffad12e6fe72bac
  | 8, 6 => 0x9980045f98a02c33988a940b9856c76d984cf6ba980b9786971b78fa9710f95096d0746a96bfd52d95f6170295beaa369575775e9415222e93ef512a936e5d7d931eceb792e0a5cc92b76c1d925f47ca925af4c592251e769222e77091b2561391b13f58916cbbed913ca0a89132947790bdf75290bb5efa909a114e903fc8419016997d8f7e85b78eb3789d8e2754df8dd20ff78d8d8c8c8d2c92838d1b13c98cf9d90f8c564a1f8b56f2bb8b44b64e8b0bc2d48af104c38abc432d8a59084f891d8b7388c3370788ac81ce887fc3178836d176882cc92987d44ae6878f7c0086ca8c4986c9d4be869920c38679d8ee863e8dca863e57cd8639c55f85e9baae
  | 8, 7 => 0xac905a35ac857047ac0707d9ac040c56ac03c689aba938e9ab8dad2dab8d39dcab8343f3ab623f55aaab0016aaaa1b96aa84aba5a9dcb0daa9791b16a912b9cca9026a7ca854886da850758ba82ec5e4a8249728a7d6ccb2a787170ba776da72a741f7d4a7325707a6c36e48a69ea38aa641cd3da5fc1e2aa5cea71aa5979a20a54897d8a5131d6fa4219285a3615ec1a2dc573ea22ad984a1893cd7a1227608a11191f4a02f27bea01ea369a011c4b79fdffdca9f859b959f7083209f665d639e3da5289ddc40279d99e6009d4346a79cc887c49b7d32859a7705c09a6fb1559a3282559a24df759a1ae87b99f3538199e605dd99d58c1399a889eb999eced8
  | 8, 8 => 0xc3c94e1ec35c2706c31a71ffc2838668c1c961a3c1a239bcc1a17268c05ae385c01f313fbffa6377bf203be4bf153675bf043721beaa9bedbe46a967be3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbcb2b5c1bbe65413bac7e909ba7e2584ba6a3759ba6412eaba5dd02cb9c254c7b9b7a8a6b94a71c2b917cd8fb91526ddb8abfda2b806f20db7f3667ab7df36a2b777c4cfb7304f88b6e81122b6b87180b5f3d32ab4c98cf1b398956eb38bd90ab359fd8cb34f9867b3491b5db2eae545b295fdaab288bb04b1c03c6db12b8a76b07988ffafe6373aafb0ccd5af86cb7baf8218c1ae13f666adeac070ad3efc7bad2b887face500f9accc7517
  | 8, 9 => 0xde19c3cddd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3dad0c3dddaa5403eda3e4308da3bba91da3858d9d9d7a6ccd980a4dad92f797bd8a058a1d83ae811d76b586dd7575791d744e4e4d7202886d6d9413cd5e9f6c8d5a17579d5785759d54d50f2d529c304d4e53f99d4518c1cd4029aa7d3360f72d3261dd9d303e22ad2ef6187d292fa8ed1c8715bd0cad57ccf7e006acf539ec1cf1ff9efcee30d64cecd8243cdd18bfbcd75390ecd3d5fe9ccaea0ebcb9ed109caa8a944c926dd4dc8da1223c88e04d1c7cdd10dc78e6c5ac702c5f5c6d9260ec6961c3bc609afffc5ef678bc5be8018c5abd254c4fea445c4c3a943c423cc4ac401c7bc
  | 8, 10 => 0xf43ab31cf3b5d1abf35ebae6f2d80fa1f2301733f1551f9cf110d2ecf0c94cbff08bbb4af023cf4bf00f0daaef8f5aa1ef7c4a35ef602a22ef463ff4ee7f9804edaeb856ed4cb68ceca13251ec4689c7ec2c772dec02065ceb9a0147eb6e52dfea52f08fe9c11186e98d012ee98519f3e955a311e90c618ae8f8b3cbe85b1d81e815afe5e7b46f4be7919837e68b6b72e646e807e5b9d19ce5b3348ae5439b84e4ee52bee4b34988e49af9b4e48b24f7e3db6be9e39c45fae2b31bb3e2699555e2466b42e1daa23be1b418c1e1693461e145aa89e052c65fe02ff8c6dffc3c88dff6d8e6dfdbee33df752a01df333469def13f23deea97d0ded08536de2370f6
  | 8, 11 => 0xff42f187ff1600c5fea82cddfe1aa226fdcbb131fd6e4288fcfd74c7fc481500fbd7cab9fba678c4fb8c9ad2fb7f6cb6fb443382fb10db2cfaf0487bfa3b72c5fa15893bf9305a69f7ee0caff7705476f5fca222f5d284e5f50052a3f4d53b27f4a87c20
  | 9, 0 => 0xfbb07c3ffaf0487bf1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c03d8b37be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa11191f49222e770904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13e1a552c3dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe415d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeecccceeeeccccaaaa0000aaaa0000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffaaffaaffaaffaa0000000000000000ffaaff00eeaacc00ffaaff00aaaa0000cc88cc88cc88cc88cc88cc88cc88cc88ffaaff00aaaa0000ffaaff00aaaa0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 2 => 0xffff0000ffff0000f0f00000f0f00000f000f000f000f000f000f000f000f000ff00ff00ff00ff000000000000000000ffffccccffffccccffffccccffffccccff00ff0000000000ff00ff0000000000aaaa0000aaaa0000aaaa0000aaaa0000ffffff00ffffcc00ffffff00ffff0000ff00ff00cc00cc00ff00ff0000000000
  | 0, 3 => 0xeeeeeeeeeeeeeeee0000000000000000ffaaff00eeaacc00ffaaff00eeaacc000000ffff0000ffff0000ffff0000ffff0ff00ff00ff00ff00ff00ff00ff00ff0ffffffffffffffffccccccccccccccccfafa0000fafa0000f0f00000f0f00000fa00fa00fa00fa00f000f000f000f000ffaacc88ffaacc88ffaacc88ffaacc88
  | 0, 4 => 0xaa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffeeffccaaaa0000ffeeffccaaaa0000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8eeeecccceeeecccceeeecccceeeecccc55aa55aa55aa55aa55aa55aa55aa55aaeeee0000eeee0000eeee0000eeee000088888888888888888888888888888888
  | 0, 5 => 0xf0f0f0f0f0f0f0f00000000000000000fafafafa00000000fafafafa00000000aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffccccffffcccc0000000000000000ffffff0000000000ffffff0000000000fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffa0a0a0a0a0a0a0a0
  | 0, 6 => 0xffff0000ffff0000aaaa0000aaaa0000ffffcc88ffffcc88ffffcc88ffffcc88faaafaaafaaafaaafaaafaaafaaafaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccccccccccc8888888888888888aaaaaaaaaaaaaaaa0000000000000000ff0fff0fff0fff0f0000000000000000ffffffff00000000f0f0f0f000000000
  | 0, 7 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffaaafaaafaaafaaa0000000000000000eeeeeeeeeeeeeeeeccccccccccccccccffaa0000ffaa0000ffaa0000ffaa0000fafafafafafafafa0000000000000000eeaaeeaaeeaaeeaa000000000000000000ff00ff33ff33ff00ff00fffffffffff00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fffffffffffffffff0f0f0f0f0f0f0f055555555555555555555555555555555ffffffffffffffff8888888888888888ffffccccffffccccaaaa8888aaaa8888aaaaaaaaaaaaaaaa5555555555555555ffffffffaaaa8888ffffffffaaaa8888ffaaff88ffaaff88ffaaff88ffaaff88
  | 0, 9 => 0xeeaacc00eeaacc00eeaacc00eeaacc00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333cccccccccccccccc0000000000000000ff00ff00ff00ff00ff00ff0000000000fafafafafafafafaf0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 10 => 0xffaaff88aaaa8888ffaaff88aaaa888899999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ffff00ff00cc00cc00ff00ff00cc00cc00cccccccc88888888cccccccc88888888ffccffccccccccccff00ff00000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333
  | 0, 11 => 0xffaaffaaffaaffaaffaaffaaffaaffaac888c888c888c888c888c888c888c888cc88cc88cc88cc888888888888888888fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceaeac0c0eaeac0c0eaeac0c0eaeac0c0ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff
  | 0, 12 => 0x3333333300000000ffffffffffff0000ffff0000ffff5555ffff5555aaaaaaaaaaaa8888aaaaaaaaaaaa8888337733773377337733773377337733770055005500550055ffffffffffffffffffffeeeeffffeeee0000000000000000005500ff5555ffff005500ff5555ffffffccffcc00000000ffccffcc00000000
  | 0, 13 => 0xfff0fff000000000fff0fff000000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffff00ffffff000000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff0055005500ff00ff0055005500fafa0000fafa0000fafa0000fafa0000ff0fff0f00000000ff0fff0f0000000000000000ffffffff00000000ffffffff
  | 0, 14 => 0xff00ff00ff00ff00ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0ffff8888ffff8888ffff8888ffff8888dddddddddddddddddddddddddddddddd444444444444444444444444444444443333000033330000333300003333000033333333333333332222222222222222ffffffff00f000f0ffffffff00f000f0
  | 0, 15 => 0xffffccccffffccccffff0000ffff0000ffffffff00ff00ffffffffff00ff00ffffffffff88888888ffffffff88888888afafafafafafafaf0f0f0f0f0f0f0f0fffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefafafafafafafafaf8f8f8f8f8f8f8f8
  | 1, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff00ff00ffffffffff00000000f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffff00f000f000f000f0fffffffffffffffff0f0f0f0a0a0a0a0c000c000c000c000c000c000c000c000fafafafafafafafafafafafafafafafa00000000ffccffcc00000000ffccffcc
  | 1, 1 => 0xffffcc00ffffcc00ffffcc00ffffcc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffaaffaa00000000ffaaffaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffff0000aaaa0000ffff0000aaaa000011113333111133331111333311113333ffffffffccccccccffffffff00000000
  | 1, 2 => 0xff88ff88ff88ff88ff88ff88ff88ff88ffffffccffffffcc0000000000000000ff88ff8888888888ff88ff8888888888ffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff0fff0fff0fff0fff0fff0fff0fff0f
  | 1, 3 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0aaaa8800aaaa8800aaaa8800aaaa880000003333000033330000333300003333ffff5555ffff5555ffff5555ffff5555fa00fa0000000000fa00fa0000000000ff00ff0000000000f000f00000000000ffccffccffccffccffccffccffccffccffffffffffffffff3030303030303030
  | 1, 4 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa5500550055005500550055005500550000007777000077770000777700007777ffff5050ffff5050ffff5050ffff50500000aaaa0000aaaa0000aaaa0000aaaa05050505050505050505050505050505f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 1, 5 => 0x11111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffffffff0c0c0c0cffffffff0c0c0c0c0fff0fff0fff0fff0fff0fff0fff0fffaa88aa88aa88aa88aa88aa88aa88aa88f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e055557777555577775555777755557777
  | 1, 6 => 0x3333000033330000ffff0000fffff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0000033ff000033ff000033ff000033ffffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a000000000000000000000ff00ff00ff00ffffff5500ffff5500ffff5500ffff5500aa00aa00aa00aa00aa00aa00aa00aa00
  | 1, 7 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ececececececececececececececececffffddddffffddddffffddddffffddddffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaaffffffff00000000ff00ff0000000000fc00fc00fc00fc00fc00fc00fc00fc00
  | 1, 8 => 0xff00ff0fff0fff00ff00ff0fff0fffffffff00ffffff00ffffff00ffffff00ff00ff00ff000000ff00ff00ff000000ffffffccffffffccffffffccffffffccff00cc00ff00cc00ff00cc00ff00cc00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa005ff05ff05ff05ff05ff05ff05ff05ffff55ff5500000000ff55ff5500000000
  | 1, 9 => 0x5555555555555555ffffffffccccccccffffffffccccccccfafafafa00000000f0f0f0f000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa8800ff00ff00ff00ff0fff0fff0fff0fff07070707070707070707070707070707ffffffffffffffff555555555555555555555555555555550000000000000000
  | 1, 10 => 0xff00ff00fc00fc00ff00ff00fc00fc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0aaaa8080aaaa8080aaaa8080aaaa8080ffffeeeeffffeeeeffffeeeeffffeeeeaaaaaaaaaaaa0000aaaaaaaaaaaa00000000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f000ffff1111ffff1111ffff1111ffff1111
  | 1, 11 => 0xffff0055ffff0055ffff0055ffff00550000000000000000333333333333333305050505050505050f0f0f0f0f0f0f0fffffaaaaffffaaaaffffaaaaffffaaaaffff0c0cffff0c0cffff0c0cffff0c0cffffffff000f000fffffffff000f000f0000ffff0000ffff0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 12 => 0x7777777777777777f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff55ff55ff55ff55ff55ff55ff55ff55f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00f000f000ff00ff00f000f000fffffffffffffffff000f000f000f000ffff0000ffff0000ffffccccffffcccccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 1, 13 => 0xcfcfcfcfcfcfcfcf00000000000000000f0f0f000f0f0f000f0f0f000f0f0f0000fa00fa00fa00fa00fa00fa00fa00faaaaa8888aaaa8888aaaa0000aaaa000000000000ff00ff0000000000ff00ff0000000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 1, 14 => 0xffff4444ffff4444ffff4444ffff4444ffffccccaaaa8888ffffccccaaaa8888ff00ff00ff00cc00ff00ff00ff00cc00faf0faf0faf0faf0faf0faf0faf0faf000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0000000000000000ffaaffaaffaaffaa00002222000022220000222200002222
  | 1, 15 => 0xff00ff00cc00cc00ff00ff00cc00cc0000ffff0000aaaa0000ffff0000aaaaff00ff0088008800ff00ff0088008800aaaaaaaa88888888aaaaaaaa88888888ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffffff0505050505050505
  | 2, 0 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f00000000033223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffcccc0000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc
  | 2, 1 => 0xff00ff00ff00ff0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffff0000ffff0000ffff0f0fffff0f0ffffff0f0fffff0f0fffff0f0fffff0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff00ee00ee00ff00ff00ee00ee00
  | 2, 2 => 0xff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f000000000fafafafa00000000fafafafa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffff5555ffff5555ffff0000ffff000000000000ffffffff00000000ff00ff00ffffffffffffffffffffffff00000000
  | 2, 3 => 0x7700770077007700770077007700770000ffff0000ffff0000f0f00000f0f055ff55ff55ff55ff55ff55ff55ff55fffafac8c8fafac8c8fafac8c8fafac8c8fffffcfcfffffcfcfffffcfcfffffcfc0000eeee0000eeee0000eeee0000eeee00ff00ff33ff33ff00ff00ff33ff33ff32323232323232323232323232323232
  | 2, 4 => 0xffffffffffffffff00ff00ff00ff00ffccccccccccccccccddddddddddddddddfffcfffcfffcfffcfffcfffcfffcfffc00000000ffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaaff00f000ff00f000ff00f000ff00f000ffffffcc00000000ffffffcc00000000ffffff00ffffcc00ffffff00ffffcc00
  | 2, 5 => 0xffffffffffffffffa8a8a8a8a8a8a8a8ff00ff00ff00ff00cc00cc00cc00cc00ffffffff05050505ffffffff05050505ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffffffffffffffffffffccccffffcccc5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fee00ee00ee00ee00ee00ee00ee00ee00
  | 2, 6 => 0xaaff0000aaff0000aaff0000aaff0000ffff0000ffff0000a0a00000a0a00000000f000f000f000f000f000f000f000f00000000777777770000000077777777ff00ff00ff00ff00ff00ff00ffffffffffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffffffffff0055005500550055
  | 2, 7 => 0x50505050505050505050505050505050aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa00f000f000f000f000f000f000f000f00ff00ff00ff00ff00ff0fff0fff0fff0fffffccccffffccccf0f0c0c0f0f0c0c0ff88ff8800000000ff88ff8800000000cccceeeecccceeeecccceeeecccceeee0000000000000000fafafafafafafafa
  | 2, 8 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00afaf0000afaf0000afaf0000afaf0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ccddccddccddccddccddccddccddccdd00550055005500550055005500550055ffffffff00000000ffffffff0f0f0f0ff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 2, 9 => 0xff00ff00ff00ff00fa00fa00fa00fa00f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffff0000ffff5555ffff0000ffff5555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa222200002222000022220000222200000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffff00ccffff00ccffff00ccffff00cc
  | 2, 10 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffff0c0c0c0c0c0c0c0c00ff00ff00ff00ff00ff00ff00000000aaffaaffaaffaaffaaffaaffaaffaaffff0cff0cff0cff0cff0cff0cff0cff0cff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055
  | 2, 11 => 0x3f3f00003f3f00003f3f00003f3f00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fffaaffaaffaaffaaff00ff00ff00ff00ff00ff00ff33ff33ff00ff00ff33ff330000000000000000eeeeeeeeeeeeeeee88ff88ff88ff88ff88ff88ff88ff88ffff00ff00ff00ff00ff00ff00f000f000
  | 2, 12 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0000ff00ff00ff00ff00f000f000f000f0aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 2, 13 => 0xeecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a000a000a000a000a000a000a000a000ffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff0500000000000000005f5f5f5f5f5f5f5fff00ff00c000c000ff00ff00c000c000
  | 2, 14 => 0xf0f0f0f000000000f0f0f0fffffffffffff0000ffffffffffff0000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f000f000f000f000
  | 2, 15 => 0xffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ff00ff00ff00ff00ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000000000555555550000000055555555
  | 3, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 3, 1 => 0xffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffee
  | 3, 2 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffffff0000ffff0000000000000000ffff000000000000ffffffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 3, 3 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000ff000000ff000000ff000000ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffff00ffffff00ffffff00ffffff00ffffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 4 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffff00ff00ffffffffff00ff00ffffffffaaaaaaaaffffffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff00000000ffff0f0fffff0f0fffff0f0fffff0f0f
  | 3, 5 => 0xffffffff55555555ffffffff55555555ffccffccffccffccff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa0000000000000000cccccccccccccccc
  | 3, 6 => 0xffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff00005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 3, 7 => 0xffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 3, 8 => 0xfffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f030303030303030303030303030303030ffffffffffffffffaa00aa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 3, 9 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffffffffcfcfcfcfffffffffcfcfcfc
  | 3, 10 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x90101c0c0c5058080e0602a824040a0301541208038180aa040180802005
  | 6, 0, 0 => 0x203c0407110158080301084401f60207804070301582608038183a0560a04c040a030158080f03818380560200c041b030058081a0c81c0c0560c04c040703015808170b01c0c156080080e0609015828130401c0c056098080e0609031822100101c0c0560203c040e0301581203038181a056
  | 6, 0, 1 => 0x200c0412198c9828130101c0c0c60784c0e06068c581e13040280c0560200c04071687d806300b81c0c2f6018b8040716815808030101c582b61503c1007030158080f1481c0c2860203c04071381582602050183a0560203c06071301584a030101c0c0560784c140606815808031208c0c056
  | 6, 0, 2 => 0x784c040a0303187813010280c0560784c10070303180803010f45a056080080e060e815878130401c0c0560200c0407168ed81e130101c0c3a6098080e060e83181e0203818720560203c70070301581e10038181a0560200c0437198c981e13038181a0c61b04c040a0301581e131a81c68056
  | 6, 0, 3 => 0x48080e480301581202038180a156048082c070301581e130b01c0c2860203c0602238cd81e10230080e0660784c0407030c5878130101c0c0c60480c040722815808030108c0c4460200c0407218c98080f018080e426209000407030158080301048401f60784c0e061f81581e130101c0c3e6
  | 6, 0, 4 => 0x203c04070315581e540114c0c0560780ca4020d8198080f0181ca20560203c06020314181e100101c0c0560784c100722815826022781c0c0560200c9207168158080f019380c056048080e06268158080f019240c3360480c0406260158080301048004b6020a40407168158080f251240e066
  | 6, 0, 5 => 0x985c2c07030158260205018240562c03c2608038198be090101c0c0560784c045e0301581e1301018ba0560200cb85b03015808172d01c0c2f60203c0607031658260803818240560784c1006260158b009018080e0662b80c0407030158080f01808ac0560784c040a22815826020b81c0c156
  | 6, 0, 6 => 0x1e1301018980c60200c04230001581e60010280c0560784c0406320158c60f098080e0660200c0407169898060203818c2056078400407228158b00f09808140660798010070301581e130101c8a0c6
  | 7, 0, 0 => 0x200cd4020381876e040780c04060012dc062e0101c0c1202b96006130101c0c1272c03c06021801c0ce04370080e0626815c080f018080c4c36b8101e6c038181a1570203cd602039140ae580200cd40203819c1e690181c0c0d02b83c045a03818d00570780c04070319c0ae043300c040703015c080f019180c4c17b8101e030101cca057
  | 7, 0, 1 => 0x203c040703134dae04079d82c0626015c0875018080e4502b8101e02030cc9a0570203c06023a1cc0ae0401818987206815c080f018080c7102b9c01e030101c0c0570200c04070307418e6f018080e0609015c28030101c8a6802b83c265c0b01c0c0570203c8c07031345ee040780c040716015c06130108c0e0602b83cc0030101898057
  | 7, 0, 2 => 0x200c0c4c068740ae041e00c100703015cf60f018080e0602b8101e033d01c0c0570780c0479101a00ae04360080e060e855c1e600101c0c4d02b8100621038181a0570203c0678038180ae0f0184c041b0312dc084a0101c0c1202b83c26770101c0c0570200c2e07030340ae0f0184c040a03015c080f01018984d02b810060203818241f7
  | 7, 0, 3 => 0x201c0c0d268740ae04078080e0626a11c08032301c0c1217b8101e030120c0e0670784c0407410180ae0f0184d02071a015cb0040a00c0e0606b83c060203819000570203c0607030340ae040780c0407228edc087f0181c0c0d02b9f81e030101c8a0573e83c0407031340ae040780c0e063e015c8214018080e0602b960080f018080e457
  | 7, 0, 4 => 0x2c01114030101c0ce04018080e0644815c080f018200e0606385006130101c8a0574403c0607030340ae04019710e060e815cb00f3780c0407033980060203818240570784c2c07030d00ae580780c5c0203819c08030101c6e4502b83c26022d01c0c0574303c0407031340ae04018080c1219815c1e5f098080c4c02b960080f01a140e067
  | 7, 0, 5 => 0x7a402607030340ae041e00c040a03015c088f018080e4502ba200602038183a0570a00c0406261a00ae0f0184c047910015c1e03039141a6802b810066a012380c057468f00602038180ae580203c940203819c080f4601c0c8b02b9f4060203818240570784c0408038180ae043b0580e0609015c1e03170080e061db96008030101c0c2d7
  | 7, 0, 6 => 0x203d3248030340ae040780c040626261c0602039143a6802b960080f018080c3371e00c0407031a00ae5f098080e0609015c2802038189a6802b8101e970101c8a057020500602038192ce04078a4040703015c1e95018080e0602b81128030101c0c0570a04c0416038180ae040780d260649015c080f01a440e0602b960086e018080e067
  | 7, 0, 7 => 0x203c06020501818e580203cec1603819c08030101c0c9d02b8101e0301018983b70203c0608038180ae044e00c044526015c080f018091c4502b9f81e0301018980570203c06020381850e5807980060203819c1e8d018080e0606383c529b0101c0c0570a04c0407030142ae580203c060203131c1e022d2680e0602b810ea02038189a057
  | 7, 0, 8 => 0xa00c2602031300ae0f018080e0634031c080f010640e0602b8101e034f81c0c0572c0100607030343ae0f0184c0e4506815c080f0101c0c4d1db8113802039149a057022640448030740ae7e078080e0626815c08030101c0c0102b8100602038193c0570200c04061b9300ae583e83c060203819c0803010186e3302b960080f0101c0c4d7
  | 7, 0, 9 => 0xa04c0407031340ae040780c0e061f815cb00f2f84c040703383c260203a9c0c0575303ca802038180ae0f098080e4552815c1e6c0101c0c680ab810060203819480570228c0602039140ae040181c0c0d51015c0802038186e4d02b8101e030101c884570203c06071a2840ae0f018b8048e03015c080f149180e0602b81028035001c0c057
  | 7, 0, 10 => 0x203d5c02038180ae0407ab40e0626815c06020b81c0c6802b83c2616038181a0570200c04070304876e7e018080e0609015d580f0181c0c0d02b80c0406261c8d00570200c4807030740ae0f098080e0655815c08030101c24aa02b80c2602039143a0570203c06a9038180ae3c0184c040703015c08030101c0ca802b83c060626034d0057
  | 7, 0, 11 => 0xa00c0430038180ae13010580e060e815cb014018080e0634383c2607240181a0570780cb887031a00ae04078080e0659055c08b1018080e4502b9fc060203818d0057020082e5a038180ae040797c04b026015c1e13038181a050ab80c040626074d00570223c0407031340ae040780c042057815c1e07030349a6802b80c042103818d0057
  | 7, 0, 12 => 0x200c0407032dc0ae0f3017c040703015c0607030481a6802b8101e02470189a0570203c045a038180ae0f3604c040703055c2602038183a050ab8101e035b01c0c0570200c0407032d40ae040780d02071a015c08032e008460602b8101e030101c0cb472c010ea030101c0ce02038189a1d34015c080f018080e0659b83c06130101c0c0c7
  | 7, 0, 13 => 0x22700607030340ae0f0981c0c0d26815c0613010840e0602baec1e02038189a0570200c0407032e80ae03098082e0703015c1e6c5c8080e060ab960089c018080e4572c1f81e030101c0ce040a00c040722815c1e135c0080e0602b81006023c884400570184c0406261c80ae130101c90060e815c1e0309818980d02b83c06100101c0c057
  | 7, 0, 14 => 0x7b082602038180ae7f0184c040703015c0803012380c1202b8a81e030101c8a0570203c0407033040ae0f6000c040722815c081401a140e0602b8101e03438197e0570184c0406260740ae04078080e0622135c080f5f0080e0602b8102803012f40c0570217c0407092c00ae580200c0407030ddc08bc018080e0602b8112e020381824057
  | 7, 0, 15 => 0x20f006020381818e040a128040703015cb00f0181c0c0d3438101e030101d92c87020500602038183ee2a0780d0a0703015c08033501c0c0d02b83d320224018d00570203c04070331c0ae143780c040703015c2602038189a1d02b8118cc50101c0c0570a00c5c02038180ae046230c040703015cb0140184c040703383c06132e21c0c057
  | 7, 1, 0 => 0x203c06160381850e03010c00e060e815cb0030101c0c1d34381028032301c0c2f72c0101e970101c0cece07928040703015c540f010580e0602b83c06496681c0c0570200c04070304888e040780c040766015c080f01114984d02b960088f018080e0670203c04070332c0ae040780c0e0665015c061303818240d02b83c0630038181a057
  | 7, 1, 1 => 0x784d8602038180ae0401808244526015c080f018091c061db81006023c81c5a0570a1800602038180ae046800c040703015c080f0401c0cb002b810060203914e4057018080e06511a00ae580203c060247019c0814018080e0636b8101e5401018400570203c0607228340ae040780c0407678c9c1e031201c0c6802b960080f2f8080eb07
  | 7, 1, 2 => 0x23500602038b40ae044500c0e0606815c1e6f0181c0c0d02b8100407091149a0575303c060203b4c0ae0f018b80e0606815cb00f0184c0e0606b8a81e0301018980571503c060203818dae04350a4040703015c08140101c0c4d02b83d3213011200c0570200c0407033480ae040797c040755015c080f688080e0602b81028760b01c0c057
  | 7, 1, 3 => 0x23198602038180ae6f018080e060e815c080f01809b03319383c06131201c0c0570a17c2602038180ae03170080e060e815cb003098080e060eb8101e4a038181a0570203dae02038180ae2a078080e0626815c080f0181c0c0d0fb8101ed60b01c0c0570200c0e06168340ae0407950040722815c08030101c0cd502ba201e03230080e067
  | 7, 1, 4 => 0x203c0606198340ae0407900040703015cb0040780c044526381006022781c0c057023700602038b40ae04250080e060e815c08db0181c0c0d02b80012030101c0c0563803c0407031340aeda0780c040703015c08030101c0c1d0fb80c26020381944057021b80607030340ae04078a4040722815c080f01809b04c193810060203819b2057
  | 7, 1, 5 => 0x78b85202038180ae580203c040722935c08030101c0c4302b8101e03013800c0570203cec07032ac0ae040780c920722815c1e600181c0c0d02b8100602039153a0570203c0606260340ae040780c100722815c08df018080e0602b8101e0301019bc4b70203c060703034dae040780c040714115c080f0101db04d1938101e0303819ba057
  | 7, 1, 6 => 0x2c01028030101c0ce04018080ed8090c9c080203048984d02b9800602038183a0570203dc602039140ae0407809c40703055cb0047080c04070338100407031c89a0570200c0406198740ae7d0780c0e0606815c08030108c0c2002b8101e07030349a057023181e08038180ae7e078080e4526815c08032301c0c1d17ba70060203818d0057
  | 7, 1, 7 => 0x203c060203819cee0401a04d4071a015c080f01b980e0602b83cbe13038181a0570200c0423039140ae040780d020723815c1e8d018080e4502b96008030101c244570205006020381876e7d018080e060e815cfc14018080e0602b80cd40203818d0057021d82c07030740ae0407b94040752815c080f01b900e0602b8101e540101898057
  | 7, 1, 8 => 0x784c8c02038182ae040780c040614131cbe130101c0c1d02b8102803010f40c0570780c040722bac0ae0f018080e0675015c08030116c0e0602ba7006130101c0c0570203c06e9038180ae0f010c0b40703015c080f01808364525b8101e03010288a0570203c5202031300ae04018082e0703055cb02a0780c04070338101e0303819d0057
  | 7, 1, 9 => 0x203c0407030a09ae04018080e0678015c080f0181c0c0d77b810ea03038181a0570784c6a02038180ae042a0080e0609015cb004078080c4c26b8101e0303819dc0570a00c0e06069a00ae04078080e0676815c080f019240c4c02b83d20130101c0c0570200c0406262740ae04018080e0676015c1e130101c0c050638101e030401898057
  | 7, 1, 10 => 0x200c04076c0dc64e580203c060703035c080f7a0580e0602b8101ee301018980570203c0407033cc0ae040780c0e0679015c080f2481c0c4d02b9041e030101c0c057020080e0626a740ae000784c10070301580613350080e0602b8101ef1018080e0670203c1007031340ae0407808b40722815cfc0f01018984d02b83c068503818d0057
  | 7, 1, 11 => 0x23dc0602039140ae0407a64100703015c08f6018080e0602b81178030101c8a0570203c06070303476e0407840040703015c1e030101c0c680fb8113803039141a0573f03c0607030340ae040a3d4040703015cb004018080e06393810520203818240570780d022e038d00ae040a17c040758015c080f01a040e0614380c0407030b4d0057
  | 7, 1, 12 => 0xa00c2607030340ae8807840040703015c08030101c0c1d1db960080203818244d73f00c0407030740ae04019240e0609015cdc030101c0c6802b810060803818240570200c0e061b8340ae04018080e06090a1c08030108c0c4c02b83cbe130401c0c05707a340602031300ae0407be4040703015c080f018080e067c3960080301018244c7
  | 7, 1, 13 => 0x1503cbe02038180ae0f01bf4040703015c080f010280c4d02ba981e030101df80570780c0407031a0dae0f018080c3334015c1e0309a140e0602b83c060203131d60570203c060203819f6e0f01ae4040722815cfc0203818244d02bbe81e030101c0c0570780c8c07031a05ee580203ca80203819c08021181c0c4d02b83d1a02038189a057
  | 7, 1, 14 => 0x203c06078240c0ae580203c520203819c0814018080e068138101e028081a000570184c0407030b40ae0f3b0580e0634015c080f0101c0cff02b8111e03038181a057078080e0626bac0ae040780c04791007dc080f01a04684c02b8101e462d01c0c2f70238c0407030480ae04018080e067f015c000f09808140602b0101e020d8189a4b7
  | 7, 1, 15 => 0x24280709038180ae0407c20040703015c1e5f09808140602b960080f018200e0670203cbe07580340ae040a00c044526015c080f01c1c0e0602b80c0e0606874d00570203d2e07030340ae0407a040e3426815d1a030101c0c1202b8101e03234180e0670203c52020381876e0f0184c04070307dc080f011680c4c02b8101e030101a0a057
  | 7, 2, 0 => 0x780c2602030cc0ae040780c8c0703435c08970101c0c1d02b81078030101c8a057018080e06093ac0ae583f03c040703135c08140101c8a4d02b83c06132301c0c2f70203c0607034300ae040180836060912dc080f01a380c0d02b9b806130101c0c0570242c0602038180ae040185c2c0703015c0803010280c1202b96008030101c0c9d7
  | 7, 2, 1 => 0x780d7202031300ae04078d4040758015c08022d01c0c1202b83cec130b01c0c0570203c0607031101ae0407808f22026815c0803012380c1d02b810068103848680572c0101ee30101c0ce0f09808360703055c080f610580e0602b8101e035001c0c0570784c0407034380ae0f099182c0703015c085f0101d601d02b83c06130101c0c6d7
  | 7, 2, 2 => 0x20500602039940ae04079b0040722855c5414018080e0602b810060203818881d72c0101e03010280ce75018080e0634015c06021805c0e0602b83d7202038189a0570184c0e06068740ae040780c040722831e200f2a0080e0602b96008030108c0e0672c03d1a030101c0ce04079288c0203819c1e130101c0c0587b81138030101c0c057
  | 7, 2, 3 => 0x780c0407034440ae580203c0681038d1c080f2e0a40e0602b81006020b81c8a0570780c0407031a076e040a00c040716015d38030101c8a6802b83c2602038280c0570200c0445261c80ae040780c8c02030cdc080f2f8200eb002b8101e03229301a0572c03c060203819d6e0401808f21210015c080f250080e061938101e29012380c057
  | 7, 2, 4 => 0x18080e061b9a00ae0f018080e068b015c080f018080c331938100602229303a05702050060203b6064e041e00c040626015c1e030101c0d1502b960080f011680e067020500406261340ae035c8080e0609015c080f01a040e341db8101e022401a280570203e2602038180ae040781c8a0d26815c0912018080e4502b81006021081c8a057
  | 7, 2, 5 => 0x200c0407034680ae04018080e2d58015e20040780c92070338102803038181a0573a80c2602038180ae040101c8a4d0e815c083c0101c0c4d02b8100602038b40a3272c01028030101c8ae04078080e068c815c080f019710e4502b8101e030101a300570203c0602039140ae043f80c040722815c080f0101c0d1702b8108002038185a057
  | 7, 2, 6 => 0x200c0407030b40ae0f0184c0407030edd3803098080e4502b8a81e03038181a0570203cbe02052c00ae040797c04078e815c080f1481c0c3402ba3c060203818d00570200e3802038180ae040780c040626031d100f018080e4502b81006021081c0c1f70246c0709038180ae040181c244506815c1e5f468080eb002b960080f01808f2207
  | 7, 2, 7 => 0x780c048e031a00ae0490150040703015c0803248680e0602b80c2602038186e0570203c04070347c0ae04018080e068f015c1e5f0101d606802b81006460b81c0c2f70003c26020381818c040a150040703015cb00f01ae404070338101e02038189a0c707a5c0407031a00ae5f1e04c040703015c08030101c240002b8101e6c0101898157
  | 7, 2, 8 => 0x20082e07031340ae040780c052603015c080f4c808904502b81028290101c0c0570203e4a16038180ae0f018080e0692015c080203130e44d02b8101e0340a38680570780c04070348c0ae00078400407030158080f0181db00d1938101e06260349a0570200c0421031300ae0f09c88040703015e4214018080e0602b81006020b81898057
  | 7, 2, 9 => 0x203cec16038180ae040181c0c7206815c08030101db01d19381028030401c0c0570784c0528038180ae04078080e0693c3dc0802031309a1d02b81028030101c0c2870780c040703110d0e8f0184c040703015cb0040a00c0406263810060203818240c70203c94020d81c0ce04010840e0626815cb0040780c0e4506b83cbe130101c0c0c7
  | 7, 2, 10 => 0x3f0500407031340ae040780c480722815c82030101c0c2d02b96008030101c8a1d70200c0c12260340ae58020f0060203819c1e97098080e0602bcb01e030101c0c0572c0102802038189ae04079710e0626815c080f958080e0602b81254030101c0c2b70203c068103ca40ae043f8080e0626815c0814019240e0602b810d8020381824157
  | 7, 2, 11 => 0x203c8c16038182ae0f018088a4c34015d100f0101c0c4d02b8101e54038181a05702051c602038180ae040780c0407034bdc0807030481a4d02b83c0613012380c0570200c040722a880ae040a00d3e0703015c080f018080ed823b81030030101c0c0570203c06020381908e0f098080f2e03015c1e5f098080eb002bcb41e030101c0c057
  | 7, 2, 12 => 0x203cd602038180ae04018080e06144d9c1e130101c8a050ab8101e29038181a057021500407030740ae0f0184c040703111c080f0b01c0d3502b83c06020381a68057078080e45269a00ae144680c040703015c080f998080e0602b810065c43818240579903c0407031340ae0f098082c0722815c080f0101c0c4d98b8101e030101c0d307
  | 7, 2, 13 => 0x200c0539038180ae580203c0e0606935cb0040180842070338105202038183a0570200c0e0606a740ae580200c041703819c1e03290080e0602b8101e039c0080e0672c010060203130e4e040780c0e0614035c28030101c0ceb02ba20060203818240570784c0407241140ae040101e6e0626815cb0040780c0c4c06b83d3260011200c057
  | 7, 2, 14 => 0x2c0101e032e21c0ce04018200e060e815c080f018080e064c38101f3c0101c0c0570200c053b038180ae04018080e0614075c0814011680e0602b8101e032481db00672c0100602031303ae0f4bce8040703015c1e03098088a4c02b9f81e07030349a0570217c780203ac00ae030101c244534015c081401a040e3402b810060203bf024057
  | 7, 2, 15 => 0x20080e0626a880ae044c808900609015cfc02038189a1d02b83c26020381a840570203c4807031340af410780c040703015cb0040101c0c4d0eb81138030101c8a0570784c0407229340ae7e0780c040703015c080f01d000f3f02b8101e160381a7c0570200c9207030740ae0407b8c0e0606815c08030101898a202b8101e900381a7a057
  | 7, 3, 0 => 0x780c0430039140ae580780c0407229a1c080f0186c0c0d25b8101e034081e880570200cd402039140ae0f098080c4c02855c080f018280c0d02b83c060203b60d03270203c0602a18180ae0f01018984d34015c08e30101c0c1d02b8101e5f0101d600c70784c0416031300ae040188c0e0606815c1e8d0181c0c0d02b960080303818240d7
  | 7, 3, 1 => 0x200c041b0307496e040a00c040766015c094a0780c04070338101f490101c0c0570200c040a030740ae04a40080e0626815c060203818e46802b8101e030381a8e2f70784c04070322c0ae1401ae4040703015c080fa30080e0602b810062403818240574680c0407030740ae0f0181c0c0d75815c080303d140c0d02b80c2602038488a057
  | 7, 3, 2 => 0x101c0c12269a00ae040a00c0e4506815c080f248640e0602b8101e0301018401f70203dea02038180ae0f0980a980703015c26020b01c0c1202b8101e5f0101d600570200c04062652c0ae030101c0c1d75815cb00407a6404480338101e5a038181a057018080c12261a00ae03171a8040703015c08030108c360602b83c26020381a00057
  | 7, 3, 3 => 0x203e9e02038180ae0f4680c100703015c2602039200c1202b83c062e0101c8a0570203c0679100340ae1409b0c040703015cb00f0184c040722b810045a038183a057098080e06090142ae040780d0a0722815c1e03098080ed81938101f4e038189a057022700602031300ae0f098080c4c26815c094d018080e0602b8100681038d03a057
  | 7, 3, 4 => 0x184c0407031c80ae040780c100a03015c080f018080e450fb83c06461801c0c2f72c01006020381944e0407d4c0e0606815c1e290101c0c6802b8101f520101c0c0570200c0407169140ae0407d44040703015c088a018080e4502b83cde030101c8a057a803c0602038180aebb0780c040703015cb0040780c48070338113802038189a057
  | 7, 3, 5 => 0x203c06070303462e0f018200e0634015c1e030101c0c283438101e020381aaa0570200d0202038b40ae0401808f2200e815c1e035c81c0c0d02b80c260203048980570784c0407032940ae0f01808600626015c1e130101ea80602b9601e0301018986870228c0602038180ae0407a0452071a015c080f250080e4502b810066a0101898057
  | 7, 3, 6 => 0x203c0602199140ae0407d60040703015c0814018080e060638101e032301c8a2f7098080e06091340ae0f010c00e0626815c080f019180f5703383cde020b01c0c0572c03c040703134d0e040780d0207140d1c1e032481c0c6802b80c040703274d0057021b80602039140ae580784c041603819c086a0101c0c4d02b8101e03038181b567
  | 7, 3, 7 => 0x22c40602038180ae040780c6a071a015c1e8d01808140602b8102803031301a05707d702602038180ae0407d6c040703015cb00f098080e4803383cc0030101c8a057020508002038180ae040780c055a03819c0814360080e060ab8101e0301114980570203c0407585080ae04078080e06ac815c080f018080e4536b80d7202038183a057
  | 7, 3, 8 => 0x200c0e45068740ae041e00c0e0606815c1e03170080c4c02b80c042303818d00572c03c06130101898e040a01c0c0d26815c06021801c0c1202b960060203818246870203c0407aa5780ae7d0780c040722815c080fae8080e0602b8101e0342818980570203c0407229340ae0f098a4040703015c080f01a140e0636b8101e760b01c8a057
  | 7, 3, 9 => 0x203c0602031303ee0f0184c920703015c06130101c0c9d02b83c060205018d0057079800416038180ae040780c04076c001c0803010185a4c02b8101e030381ac36070780c2608038180ae044500c040626015c0814018080e0631381006020381abe0570203d0a07031340ae0f3780c040626015c1e03098080e061438101e020b01c0c6d7
  | 7, 3, 10 => 0x203c0407031343ee049000c040703015c0802038185a4d02b8101e030101eca057022280407031340ae0f378080e0626815c1e5f098080e4502b8101e03b201c0c057079d8de16038180ae040780ec60703015c080f01d880e0602b8101e4a0101898057078b80407031340ae5802270060203819cb00f098080e0626b83c06020d818d04b7
  | 7, 3, 11 => 0x40780c0e0606831c1e034081c686802b8101f6a0101c0c0570203c06020381ad2e0407da0040703015c080f2f8080f6702b8101e020381acc057
  | 8, 0, 0 => 0x203c06023c81c0c1f86303c06130101c0c0580203c0681038181a0580203c065c0121c0c0580203c0602b681c0c0580203c0602038193a058670101e030101c8a0580246c28030101c0c05802050be030101c0c0580780c040724018d00580203c06020381ad80580203c06020381abc0580203c0607031141a058025ac1e030101c0c058020500602038180a2f80203c0407030349a058
  | 8, 0, 1 => 0x203c07720101c0c0580203c0602b881c0c0580200c8c020b81c0c0580780c26020d81c0c058023701e030101c8a0580200c0407030481a0580780c26020b01c0c0580203c0602b801c0c058000101e030101db03270203c0602b781c0c058000101e02031309a05788010060203818240580200c0407031143a0580203c0407030809a0580203c0602b701c0c0580203c06020381800058
  | 8, 0, 2 => 0x1006020304898057b98101e030101c0c0580203c060203b608a0580200c040703048400580203c06460101c0c0580780c2602039200c0580203c06023c818980580203c060203c100c0580203e4a030101c0c058000101e03038181a0570780c2602038180a1580780c0407031a00a4b80200d0202038183a05800160080f018080e4570203c060203914980580780c040703134d0058
  | 8, 0, 3 => 0x203c06020381aee058000101e540101c0c0572c440080f018080e068000100407030489a0570203c0602038199e0580203cbe03038181a058bb01028030101c0c0580203d02290101c0c0580203cd8030101c8a0580203c0607030340a2f8023101e030101c0c0580203cec030101c0c0580203c0479038189a0580203c07750101c0c0580203c06020381ae805807a64060203818d0058
  | 8, 0, 4 => 0x20501e030101c8a0580200c047903818240588503c060203818d0058000101e290101c0c0570203c06020381af00580203c06460101c0c1580780c2602038180a4b80203c068c0101c0c058670101e02038189a0580217c0602038183a0580200c0407030740a2f80780c2602038189a0580203c06020381a520582c0101e030101c0c0d80203c06020381960058670101e030101898058
  | 8, 0, 5 => 0x203c077b0101c0c058000101e030401c0c057000101e030101c0c287bd0101e03038181a058024a828030101c0c05807a6406130101c0c0580203c06020381a6a05802050065c0101c0c05800160080f018080c4c70203c0602039140ac880203c06350101c0c0582c0101e030101c0c2080203c06240101c0c058023701e0301018980580203d20030101c0c0580203c0602bc81c0c058
  | 8, 0, 6 => 0x780c040703114d00580203cd80301018980580203c060203819f8058bb0101e03038181a0580203c06020381a4e058020500602038185a0580203c06028481c0c058001f81e02038189a0570203c06026c0189805867010060203818240580203c06026c0186605800160080f0101c0c4d70203c0407031309a058000101e032481c0c057000100602038193a057023701e02038189a058
  | 8, 0, 7 => 0x203c0602bf01c0c0580016008030101c0c1270203c06020381a7c0580200c0407030489805802050060203818680580780d020203818d00580203cd802038189a0588503c06130101c0c0582c0101e03011e40e0682c01028030101c0c0580203c06460101c0c4b8025f41e030101c0c0580203c04076c0189a0580203c060203df00c058000101ee30101c0c0570203cbe030401c0c058
  | 8, 0, 8 => 0x203c06020d81c0c0580200c04076c01824058c18101e030101c8a0582c338080f018080e0680203c06020b01c0c0580203c065c038181a0580203c060203914e6058000101e030106c0c4b70203c07400101c8a058020501e030101898058000101e03010280c057026081e030101c0c0580203c06020381b02058026001e030101c0c0580001006021181c0c0570203c0602bf81c0c058
  | 8, 0, 9 => 0x2c0101e03016100e0680203c06020381ace0580203c06020381a880582c011b80f018080e068000101e022d01c0c0570200cb802038183a0580203cbe03010280c058000101e034081c680570780c2602038188a0580203c06020381a06058021b006020381824058020501e02038189a0580203c064a0101c0c0580797d1a030101c0c058440101e030101c0c0580003c060203819d6057
  | 8, 0, 10 => 0x203f10030101c0c0580203c0607030d01a0580203c060203e1c0c0580203c06020d81c0c1580203c06020381a1c0580203c06460b01c0c0580203c060203a1c8a0582c0101e03038181a0580001028030101c8a0570203c06020381b0c0580797c060203818d00580203c06020381b0a0580203c06020381a8e0580780c26810101c0c0580780c0407031a00a2f82c0101e030101c0c4c8
  | 8, 0, 11 => 0x203c06020381b1a0580203c0693038181a0580203c06020381992058c60101e030101c0c0580200c0407030d03a0580203f16030101c0c0580203c06020381b140582c0101e6c018080e0680203c06028301c0c0582c0100602038183a0580203c0602c481c0c0580203c0602038189a0580203cec030b01c0c058000101e03011e4400570203c06020381a7a0582c0101e030101db0068
  | 8, 0, 12 => 0x203c07910101c0c0580780c8c021801c0c0580203c06024281c0c058c18101e02038189a0580203c06020381a1a058674401e030101c0c0580797c06130101c0c0580203c06020381b200580780c2602038180a2f8020500602038181a0580203d32030101c0c058c78101e030101c0c0588801028030101c0c058c18101e0301018980580203c06020381b1c0580200c04076c0186e058
  | 8, 0, 13 => 0x102802038189a057c1810060203818240580203c060203818503480203c07970101c0c0580203c06460101c8a05800010280301018980570203f2c030101c0c0580203c06023a01c0c058000101e03039141a057026541e030101c8a0580203c06020381b280582c010280f018080e0680203c06070303524058021fc1e030101c0c058c98101e030101c0c0580203c060203e480c058
  | 8, 0, 14 => 0x79d8de030101c0c0580217c78030101c0c0580205006023c81c0c0580203c040703136bc0580203c060203ac08a058880101e03038181a0580203c0501038189a0580780cb80203818d00580203c06460101c0c2f80203c0602039140a328cc8101e030101c0c0580203c0407438189a058000100602039143a0570203cec030101c8a058cc0101e030101c0c0580203c06020381942058
  | 8, 0, 15 => 0x6701028030101c0c0580203c06810101c0c058000101e03031301a0570203c0607030801a0582c60c080f018080e0680203c041603819600580200c0407030343a0580203c07220101c0c0580235028030101c0c058000101e6c0101c0c157026541e030101898058880100602038183a0580203c0602038188a0580200c04074381824058000101e030101c0c0c70203cec020b01c0c058
  | 8, 1, 0 => 0x203cec0301018980580203c06029401c0c0580200c0407030803a058cd8101e030101c0c0580780c265c0101c0c058000101e07030349a057bb0118c030101c0c0580780c0407030d0d0058cd0101e030101c0c0580203c064601018980580203cbe030101c0c0c8026541e02038189a0580203c0602038197e05800010060203130e40572c03c060203818d00580203c060203819bc058
  | 8, 1, 1 => 0x203c06020381b3a0580203c060203cb80c058000100407031343a0570203c0602032c0980580203cec02038189a058026701e030101c0c0580203cbe030101d600582c0101e030101d0e068001600814018080e067000101e032e21c0c0570203d2e030101c0c05800010fe030101c0c0570203c0602031300a32802051b8030101c0c0580203c8c02038189a058000100602031303a057
  | 8, 1, 2 => 0x200c8c0203818240580246c1e030101c0c0580203cbe030101c0c0582c03c06130101c0c058002201e030101c0c05702050060203b600c0580203c0607030340b6080203c0407032c09a058000100607030481a057026801e03038181a0580203c0602cf81c0c058023181e030101c8a0580203c0407031340a3280203c06812301c0c0580203c06020381b3c0580203c0679038181a058
  | 8, 1, 3 => 0x203c0602d101c0c0580200c0407030480a328023181e020b01c0c0580203c0602039140a158021d8060203818240580003c060203914d0057670101e03038181a058d08101e030101c0c0580203d1802038189a0580203c06020381a2805802050d8030101c0c0580780c260203818680580200c0479038183a0580203c06020d81c8a0580203c06020b01c8a058023181e034281c0c058
  | 8, 1, 4 => 0x160080f0181c0c0d70203f4c030101c0c058bd0101e030101c0c0580203c0607031301a0580203c07a50101c0c058022701e030101c0c058000101e99011200c057023701e03038181a058d20101e030101c8a0582c0132a0f018080e068670100602038183a0580200c040703049600580203c06020d81c0c2f80203c0602039208a0580203dca030101c0c058d18101e030101c0c058
  | 8, 1, 5 => 0x2c0101e76018080e0680003c06130101c8a0570200c0407031303a058530101e030101c8a0580203c06076c0181a0580203c0602039149a058023181e030101898058023181e030101c0c6d8d48101e030101c0c0580780c040703034d00582c0101e030101f500682c0101e03230080e0680203c04070349c9a058d38101e030101c0c0580203c0416038180a158670101e540101c0c058
  | 8, 1, 6 => 0x203d32030101c8a0580780c040703080d00582c0101e030101c0cb083e8101e030101c0c0580203c06020d818980580203c06020b018980580203c07ab0101c0c058023181e02038189a05800010060203819440570203c060203b248a0580203cd803038181a0580203c0602039140a4b8000101e031201c0c0570203c06020381a840580016008030101c0c1d70203c07aa0101c0c058
  | 8, 1, 7 => 0x203c0407031340a158d78101e030101c0c0580203c060203819160580203f5c030101c0c0580203c060203819540580003c040703134d00570203c06020381b5a058021b00602038183a0580003c26020b01c0c0575301114030101c0c0580203c041b038189a0580203c0416038189a0580203c07ac0101c0c0580203c0602031300a1580200c04076c0183a0580003c060203130d0057
  | 8, 1, 8 => 0x26c81e030101c0c058c181028030101c0c0580003c2602039200c0572c0101e03bd8080e068d88101e030101c0c0580203d32020b01c0c0580203c0407240189a058d80101e030101c0c0580203c06023a01c8a0580780c2602038181a058024a81e030101c0c058d20101e030101898058020501e03038181a058022700602038188a0580003c2602038180a1570203c065c0101c0c058
  | 8, 1, 9 => 0x203c06020381b680580203c06020381b66058bb2981e030101c0c0580200c0407030480a1580003c06130101898057530101e0301018980580780c260203818400580000c040703048d00570203c0602031309a0580203c0602038185a0580200c041b03818240580203c0602a601c0c0580200c041603818240580780c047903818d0058024281e030101c8a058d20101e02038189a058
  | 8, 1, 10 => 0xd2010060203818240580203d320301018980580203c0407031340a4b8021b81e030101c0c058880101e03230080e0680203c0407031340b0f80203c060203818680580001138030101c0c0570003c2602038189a057530101e02038189a058026d81e030101c0c0580200d026a0101c0c0580203c0602031331a058da8101e030101c0c0580200c040724018240580205006c30101c0c058
  | 8, 1, 11 => 0x203c06810101c8a0586e03c060203818d00580203c06024981c0c0582c0101e030106c0e0680780c26023c81c0c0582c0101e03010580e068dc0101e030101c0c058880101e030101c0c3280203cbe0203819600580203d3202038189a0583f0101e030101c0c0580203c0602038194a0580203c060203d500c05807a64c0030101c0c0582c0118c0f018080e0680203c0602db81c0c058
  | 8, 1, 12 => 0x203eb8030101c0c0580203c0602dd81c0c0582c0101e030101c90068024281e030101898058026e81e030101c0c0580200c0407030480a4b80000c260203818240570203c06540101c0c0585301006020381824058c18101e03038181a058001601e030101c0c6870203f72030101c0c0580780c040703130d0058020500602038193a0580203c06020381a7e0580200c0407030489a058
  | 8, 1, 13 => 0x203c06020381b7c058000101e034281c0c0570203c0607438181a058000102803038181a057026f41e030101c0c058079b0060203818d0058020532a030101c0c058024281e02038189a058000101e030101c8a0570203c06290101c0c0582c690080f018080e0680780d022e0101c0c058c18100602038183a05802264060203818240580780c04076c018d00580203c0602de01c0c058
  | 8, 1, 14 => 0x2050ec030101c0c0582c0101e030101c0d8a8027001e030101c0c0583f03c0602038189a0580203c060203114980580203cbe030101c8a0580203c0607035841a058001601e03098080e0670780c260203818980582c298080f018080e0680203c0602039140a2f82c0101e030101c0c4d80203c060203d5c0c0586e03c06130101c0c0580205006460101c0c0580203c060203efc0c058
  | 8, 1, 15 => 0x203c0602038181a0582c0101e99018080e0680203c06810101898058021d41e030101c0c0580203c0407031149a0580203c06020381964058023181e5f0101c0c058000101e4a0101c0c0570203c06e30101c0c0580203c060203818880580a03c060203818d0058000101e030101c0c1f7020500602038180a3280200c0407438183a058000100602038185a0570231028030101c0c058
  | 8, 2, 0 => 0x26541e03038181a058880101e030106c0e068000101e030101866057022701e030101c8a058000101e032301c0c2f70203c065c0b01c0c0580203d0202038189a0580203c0602038195e058079b006130101c0c05800010dc030101c0c0570203c06020381b840580203c06d60101c0c0580203c06020381b820580203dca030101c8a05802050060203819600580780c260203b600c058
  | 8, 2, 1 => 0x26701e02038189a0580200d020203818240580a03c06130101c0c0580270c1e030101c0c058001f41e030101c0c057000101e02038189a0570203c0646038181a0582c012140f018080e068000101e760b01c0c0570203c0607820181a0580200c0407030488a058000101e030101898057c18101ee30101c0c0580203c06770101c0c058000101e030101c0c6d7079b006b90101c0c058
  | 8, 2, 2 => 0x203c06025e81c0c0580203c06023c81c0c0580223c1e030101c0c0580203c0407031340a2f80200c8c02038183a0580203c061603818680580203c0607030340a3280203c06022d01c0c058000100607030343a0570203c06460101db00680203cec03038181a0580203cbe0301018980580200c04791081c0c0580205006028481c0c0580203c0602031300a2f8bb0101e030101c8a058
  | 8, 2, 3 => 0x203d2003038181a058023501e030101c0c0580203c065c0101c8a058d78101e030101c8a0582c0101e030101c0c4580231828030101c0c0580200c0407030740a3280203c06490101c0c058021d80602038183a058026801e030101c0c0580203c060203b600c3280003cbe130101c0c0570203c06020401c0c0580203c06020381b880580203c0607032c01a0580203cbe02038189a058
  | 8, 2, 4 => 0x10ea030101c0c057020500602038180a1580780c040743818d005800050060203818d00570203c06810101c0c3b80217c06020381824058630a81e030101c0c0580203c0602038188e0580205006020d81c0c0580200c0407030480a2f80205006020b01c0c0582c0101e03408080e0680203c0602031300bc68e28101e030101c0c0580203d325f0101c0c0580200c0407032c03a058
  | 8, 2, 5 => 0x23181e03038181a0580203c0602039154a0580203c060203b600c058020500602038180a2b80203c06f40101c0c058bb0101e02038189a0580203c0602038d08a058000101e030101c0c3b70001138030101c8a057001f81e030101c0c057d201028030101c0c0582c0101e030101c8a05800160080f018080e0670203c0602c201c0c058bb0101e0301018980580203f8e030101c0c058
  | 8, 2, 6 => 0x672981e030101c0c0580203c061b038181a058ca83c060203818d0058e40101e030101c0c0580203c0616038181a0580203c0602039167e0580780c260203a1c0c0580203c065c01018980580203c060203819560580203cd8030101c0c0580005006130101c0c0575301028030101c0c058020500602038189a0582c0101e5f018080e0680203c06810101c680580203c060203a9c0c058
  | 8, 2, 7 => 0x203c065c4081c0c0580203c06027101c0c0580200c041b038183a0580200c0416038183a0580203c0607240181a0580780c8c0203818d00580203c04070313600058000111e030101c0c0570203c06020d81db00680203c060703036060580203c0607030340a1580205132030101c0c0580203c0681012380c0580203cb802038189a0580003c060703034d00570203c04070313516058
  | 8, 2, 8 => 0x200cb80203818240580203c0602030d0980580203c06c50101c0c058000101e03012380c0570203c060203818500580780c0407031a00a3280203cd8030101c0c1582c0101e0301018980580200c0407030740a1580203c8c022d01c0c058000101e5f0101d60057d20101e03038181a0580203c06020381a3a0580000c040703074d0057079d8060203818d0058000101e970101c0c057
  | 8, 2, 9 => 0xe48101e030101c0c058880101e030101c8a0580203c0607030340a4b80003c0613038181a057530101e03038181a0580203c0407030d09a0580203c0607030349a0582c5d8080f018080e068d20100602038183a058ca83c06130101c0c0580242828030101c0c0580203c0607030367a0582c0101e02038189a0580203c06b80101c0c0580780c0407032c0d00580200c0407240183a058
  | 8, 2, 10 => 0x780c2602038180a3280200c0407030740a4b82c010060203818240580000c2602038183a057079d806130101c0c058530100602038183a0580203d3203038181a0580200c0407031343a0580203c068103818680580203c0602039141a0583f0101e02038189a0580203d84030101c0c0580203f94030101c0c0580203c0407aa0189a0580780c26460101c0c058000101e030101c0c447
  | 8, 2, 11 => 0xe70101e030101c0c0580203c06023c818400580205006810101c0c058e68101e030101c0c058880101e4a0101c0c058022640602038183a0580203c06020381b98058000101e0301114980570203c07400101c0c0580203c0602038808a0580780c26020381960058e58101e030101c0c058020500602038188a0580203c06021e81c0c0582c0101e032e0080e0680200c04070304868058
  | 8, 2, 12 => 0x27401e030101c0c0580780c041603818d00582c0101e030101c0c3480203c06023c81c8a058670101e0301018400580001028030101c0c057880101e0301018980580203d3203011200c0580203c06c30101c0c058cd81028030101c0c0586303c060203818d0058024281e03038181a0580273c1e030101c0c0580203c0602031337c0580203c060203819a6058000101e02039149a057
  | 8, 2, 13 => 0x203c06028081c0c0580203c06020381ac20580780c0407031a00a158880101e02038189a0580203c06020313384058000100602038488a057e88101e030101c0c0580203c0602031301a0580780c041b03818d0058
  | 9, 0, 0 => 0x530101e030101c0c0580203c0602038189a058d20101e030101c0c0580203c0602039200c0580203c0602038180a1580003c060203818d00570203c06020d81c0c0580203c06020b01c0c058023181e030101c0c0580203c060203819600580203c0602038180a328000100602038183a0570203cec030101c0c0580203c06460101c0c058000101e03038181a057026541e030101c0c058
  | 9, 0, 1 => 0x203c0602038181a058880101e030101c0c058000101e030101c8a0570203c060203818680582c0101e030101c0c0580203c065c0101c0c058bb0101e030101c0c0580203cbe030101c0c0580203c0602038180a2f8000101e030101c0c0570203c06810101c0c0580203c0602038188a058024281e030101c0c0580203d32030101c0c0580203c0602038180a4b80003c06130101c0c057
  | 9, 0, 2 => 0x203c060203a1c0c0580001028030101c0c057c18101e030101c0c058020501e030101c0c0580203cd8030101c0c0580203c060203b600c05800160080f018080e0670203c06020381898058023701e030101c0c058670101e030101c0c05800010060203818240570203c06023c81c0c058000101e02038189a057000101e0301018980570203c06020381840058
  | 10, 0, 0 => 0x101e030101c0c057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccb3295b45cedcb272cbe4d3cbbaaeaf796fe3dfbcbef3d97ff3dffffffffffffffc80420020824001ffffff0024401ffffffea001480fa3e52fe1ffc0fe83f94ff81ff05795f879cfc3c4be52fe7cb2fe7377ceb5ffb77fde5f0082bffc410ababde5bf8f7ed26b4964db4977
  | 0, 1 => 0xffc084ffe8112fffc020fffe10464b9422d52e69652d9507256e5a143503c3181e1da0d680c1a680c7ffffffffffffe40210010412000fffed6fffffd2fffffb4ffffb44665994ada2e76e593965f269e5dffffb5ab7e8c4bffffed1fffad115e57e1e73f0f12f94bf9f2cbf9c
  | 0, 2 => 0xffc084ffe8112b7d8020fb6c104551528790fc204b412ca7c80fe03e8f94bf87ff0080020020804001ffe75bffdbbfffffe5d7ffffb7ffa3e528012200fe83f945000a402ae04216f40893cbe01017ff0823fffb5bfffff4bffffed3fffed11f47ca5b42fd81fd07f29a003480
  | 0, 3 => 0xddf7ef7ffdfff201080082090007fff6b7ffffe97ffffda7fffffa000fdec005fbb4000ff7c0007beeaa2b441b00f70d2934d00dc807cfffffffffffffeb37acbe6dbcbbffe0427ff40895bec0107db60823e8f94bf87ff02da0b653ec07f01ffe75bffdbbfffffe5d7ffffb7f
  | 0, 4 => 0x5014422c1c7807801e102f807b00280f010ce01c08a423c14b23c73fffffeb7e8c4bffffffdfffad11df77f3f7bf9fbbfdeffffbeffffddf3ad7feddfffb7f2ebefffdbfd7f5dee9f1c3fc3ff0f7e83fc27f770211ffa044bedf0083bff8410892252128895a924a49649a4977
  | 0, 5 => 0xaf2bf0f39f878000000080010007fffffc0091007ffffffa80052015746b4b7b16fde5f49acbff96feababde5bf8f7ef2fb4d65ffcb7ffff3adffeddff201000082090007fff6b40091007ffffda28005203e8f94bf87ff03fa0fe53fe07fc1ffffffffffffe62b18f156daf1c
  | 0, 6 => 0xffc084ffe8112797c020affe1047ff9d6fff6effffff975ffffedffffffffffffffffffffffffffffe0a03c0433807022908f052c8f1cccb3295b45ced492524ba4d34bbaaeaf796fe3df900840001040003ebf97ff9fff1c80420020824001ffffff00244016fb5bf8a001480
  | 0, 7 => 0x50d40f0c607876835a03069a031fffffffffffff90084004104800377dfbdfff7fffacdeb2f9b6f2efff8109ffd0225fff8041fffc208fffffffffffff201080082090006efbf7bffefff9008400410480001706b497a04fc05f01acbff96ff55d4bbe4ff08f2d6cb2ff237f83
  | 0, 8 => 0x55d5ef2dfc7bf3158c782b6c78e7ffffffffffffdbed6fe7db6fe72a8a843480e1021a086134006101ffffffffffffed26b4974db6977fff3adffeddff797d26bafff5bfaaeaf796fe3dfd3494c229044203fffffeb7f9effffffffdfffbffffffffffffffffffffffffffffff
  | 0, 9 => 0xddf2847feddd2fb7f2a0efffdb44e33932b92db551894647124e4501706b407800fc05f01ac01f803e6699ad497462469b1a683658688ccb3295b45ced000000080010007d1f297f0ffe07f41fca6900d203ffffffffffffedf6b7f3edb7f39906400b40b9819406501c903960
  | 0, 10 => 0xffffffadfe7bffffffff7ffefffb34c9cc4a3256a6d29a79a6927dfe8f94bf87ff0085b21ae09dc03ff47ca5b42fd81fd07f29e903de0ccb32909444adcb272cb64d2cbbff5fbdedabf76ff41fca6800d203ebf87f798ff1fbadee1f5a6e1c7996652b68b9da2990a69324a688
  | 0, 11 => 0xfffffffffffffffffffffffffffe65994ada2e76e593965f269e5df32cca56d173b5249492e934d2efdf77f3f7bf9fbbfdeffffbeffffdde3a47fed97afb7e0e8efffd8e7d1f297f0ffe05b416ca7d80fe02bcafc3ce7e1e1209480e124c0c60000000000001bfdeffefbedfff
  | 0, 12 => 0x24a811200000002ffe5bfffe0427ff40897fff0d27fff4a215757bcb7f1efde5f79ecbff9efe6699ad497462469b1a6836586880000000000000dfef7ff7df6ffffffbf7fffefff9008400410480000004a548173b4000012e00052effd7ef70024401ff4ffbea001480
  | 0, 13 => 0xff3ff28012200ffcbffc5000a407ff1d27ff6cbd7fff0747fffec73fffb5bfffff4880420020824001ffffffffffffffd27f29ff13fe0fa3e52d213a40fe83f94d001a407fe0427ff40897ffe0107fff0823ebf97e0048803fadfe5d4002900000000ffdbbfe00000015ffeb7f
  | 0, 14 => 0xfa3e52fe1ffc0fe80800ff811007f9ff97fcfffc7fe5ffe7ff2fff3ff46b7ffb16fffff49affff96ffdd7673b68f9db9f4e79fe9a79f788220052018408202080c00180019a04252540891a6c0100d960820cd335a92e8c48c1630c02cb0c11ffffff0324471ffffffea0c949c
  | 0, 15 => 0xfff3adffeddfffffc020ffff1047fffffc0f911ffffffffa83f527ffffffe2559ab7ffffffdd34bbeeababde5bf8f7ed06b4060d34063ffffff80b2212fffffff502ca445795f879cfc284be52fe7cb2fe2377dfbdfff7fffedffbefbfffefffffffffffffffffffffffffffff
  | 1, 0 => 0x8c2320530586883020c8e041c8a7fffffc0f911ffffffffa8045202bcab43ce7e1425f296d3e597f11ffffffffffffe42b10d104da01cfffffffffffffb7dadfcfb6dfce4411002902c2041010407000e403ffffffffffffffffffffffffffe000000fe9bbda00000015fa6b77
  | 1, 1 => 0xfff284ffeddd2ffff2a0ffffdb4665994ada2e76e593965f269e5dffffffe0048803ffffffd40029015fd7fbe7ff0ff2ffcbfff2fff9f0501a001800380148068006400e7fe04256f40897ffe0103fff082088314a004880012034504000901ffffffb6afddbfffffffa003480
  | 1, 2 => 0xfebf7bff5ffedffa7fdfffd3ffbfffffffffffff900840041048003fafdee2559ab7fe9ff7dd34bbefff8109ffd0225fff8041fffc208dcf72f5f65fefeb37acbe6dbcbba048048420242a4129018249018ebcafc3ce7e1e25f297f3e596d11f5fcbffcfff8ffd6ff2fff37fe3
  | 1, 3 => 0xaf2bf0f39f87897ca5fcf965fce2ae84216f62c93cbe91017ff2da0003148004880000034500000901ffd529ffd72a5fffc349ffff288fa3e528012200fe83f945000a407d1f2940091005b416ca28005203fafdeffd7ffb7fe9ff7fff4ffefffffffffffffe69b1a69365a688
  | 1, 4 => 0xfffffffffffff797de7bafff7bfffffffd6ff3dffffffffbfff7ffea8a843480e1021a086134006100005ca400274800005b280003480ffea94ffeb952fffe1a4ffff944000ab5800a3568000f2d800035dc0000000000000000000000000015e57e1e73f0f12f94bf9f2cbf9c
  | 1, 5 => 0x2208108002000048010410000407d1f297f0ffe07f41fca7fc0ff82bfaff7cffe1fe5f697f3e5b7f39ffffff10a4d0bffffffea9254e355d5af0de07bf697da6b06fe03faa4ab596ae3d6bc92f2d97e93ddebcafc3ce7e1e25f297f3e597f39545ca5a4274810d05b29a003480
  | 1, 6 => 0xc5200122000003fdf0000efbd795f879cfc3c4be52fe7cb2fe700035ec00488b4000357c000092fffffffffffffe49212092412080fffffffffffff3010c10ab09780000000000000000b6035803b007fffaa53ffae54bfff8693fffe510a028845838f00f003c205f00f60
  | 1, 7 => 0x1044060420302201080002080007d1f297f0ffe07f41fca7fc0ff8336cfa5ef773f76dbdbefb7dfefffff77bffdfbfffffe7dfffffbffffffff81f223ffffffff507ea4f801fbd800bf768001fef8000f7dffffffe0048803fa4fe514002901d474a1f43f981bd06f29fb03fe0
  | 1, 8 => 0x5c1ad0de05bf017c06b06fe03fffff6b7ffffe97ffffda7fffffa3e8f94bf868c03fa0fe53fe02d01ffffffffffffffffffffffffffffa3200fe0ddc0fe83280ff81db07f9ff97fcfffc7fe5ffe7ff2fff01706b407800fc05f01ac01f803ff47ca50024401fd07f28a001480
  | 1, 9 => 0x868218450008407fffffedabf76ffffffffa69f7dffffffe0048802df6b7f14002900ababde5bf8f7ef2fbcf65ffcf7f05c1ad01e003f497d26b04fe03f8822030210181100840001040003ffffffffffffe9a4a6134826101545421a40708000000010002000
  | 1, 10 => 0xfa3e52fa1fec0fe83f94fd81ff07f9ff97fcfffc5be56fe7db2fe71570690b7b04e9e5f01a0bff9639ffefdffffbfffffffdf7fffff7f55d5ef2df8312797de7b2ffe304001fbd800bf768001fef8000f7dfe8f94bf87ed03fa0fe53fe07f01ff9129ffd4225fff8249fffc288
  | 1, 11 => 0xffc084ffe8112fffc020fffe10400000000000000a6429a0c921a200000000000001209480c12480c7ffabdffff8f7ffffbcf7fffcf7fffd08dffe8597fffd223fffe135ffffffc039103fffffffa80d520c00fdec005fbb4000796c0005aefffffffffffffef2fbcf75ffef7f
  | 1, 12 => 0x96ca5b45924b445795f879cfc3c4be52da7cb2fe23e8f94bf87ff03fa0fe53fe07fc15e57e1e73f0f12f94bf9f2cbf9cfa3e52f21fa40fe83f94f901fc07ffffffffffffdb496ca7d84fe03ff0213ffa044bfffcbaffffb6ff996652b68b9db964e597c9a7977
  | 1, 13 => 0xdcf72f5f65fef20108008209000286a0306303c1341ad00034d01801706b407800fc05f01ac01f803eaba35a5bd8b7ef2f80405ffc2080000007e0ddc00000000af815b00000003fc6efc000000057f2adf2bcafc3ce7e1e25f297f3e597f38a1a81e18c0f0ed06b4060d34063
  | 1, 14 => 0xffe284ffe9952fffe0a0ffff9047ff9d6d6f62dfffff975bfff6dffe8f94bf87ff03fa0fe53fe07fc1fe7fe5ff3fff1ff97ff9ffcbffc05c1ad01e003f017c06b2dfe5bfa86a9786303d7b41ad25834d01dc00000000000037fbdffdf7dbffe000884002040000018200000400
  | 1, 15 => 0x5c1ad014002d017c06b005200b801fbd800b3568001fef800077dfe8f94a2059a03fa0fe51d203bc0ababde12a8d5af2fbcf649a4d77fffffffffffff201084b820900bffffffc009116fffffffa800525fe8f94bf87ff03fa0fe53fe07fc1ffffffffffffe40210010412000
  | 2, 0 => 0xaf2bf9f39f87d97ca5fff965fcfd795f879cfc3c4be52fe6800d200cd335a92e8c48d3634d06cb0d10ababde5bf8f7ef2fbcf65ffcf7f50d40f0c607876835a03069a031fffffffffffff90084004104800337ceb56f973ff2dfcbaf93ff2fe090252028005a024809600a4017
  | 2, 1 => 0x5c1ad01e003f001000000080007d1f297f0ffe03c00f0857c0bd82bcafc3ce7e1e045211e2a595e38a9aa5e1ac8f5ed26b4964db4977ffc084ffe8112fffd223fffe135fff5fa7fffcbd7fff2fe7ffffe72bc8e83ce361e25f283a3e597639f47ca5fc3ff81fd07f29ff03fe0
  | 2, 2 => 0x5c1ad0180038017c06b006400e0000003ff6eff800000055b6ac70000001ffb77fc0000002bffd6fe028108014002400b00400058008fa3e52fe1ffc0fe83f94f681ef07ff54a7ff5ca97ffe0107fff8820000001ffb77fc0000002be256c1ffffffffffffffffffffa413480
  | 2, 3 => 0x1408400a00120058020002c004001fbd800bf7680016ee0000f652bfaef74f8e1fe1ff87bf41fe13fffe75bffdbbfffffe5d7ffffb7ffffbfdffffdffffff7fffffffff801bb5800af768001f6d8000f5dc1706b497a04fc05f01ac2df843e6699ad497462469b1a683658688
  | 2, 4 => 0xfffffffffffff217c86b827f00fe65994ada2e76e7d39e7fa69e7dffeffefff7fff7ffbffffffdfffe000000ffdbba400000015ffeb680000007feddff0000000afff5bffd15287f0fca07f412ca7fc0fe03fffffe0048803ffffffd4002901fffdadfffffa5fffff69fffffe8
  | 2, 5 => 0xfffffffffffff797de7bafff7bffd1f297f0ffe07501d407340e583fffffe0048803ffffffd4002901ffffff0024401ffffffea0ed49ffa3e52fe1ffc0fe82d94ff81fc07ffffffffffffffffd75ffffedffebf87f798ff1fbadee1f5a6e1c7b06c84fc3bf81f407d21df03f60
  | 2, 6 => 0x55c0842de8112797c0202ffe1047fe0427ff408918ac01055b60820030034018001c00d000c0068006000000ed532a40000001165a208fa3e52fe1ffc0fe83f94fff7fffffffffc0a9116fffffffa829525fffffffffffffc84d212e096c02fffffffffffffe40210010412000
  | 2, 7 => 0xaa2a10d2038408682184d0018402a8af116ce3dc3ca4f3c17f23df14050083001e01a0068001a000c1f47ca5fc3ff81fd4ff2fff27fe3fff3adffeddffb7da0e8fb6dd8e7f5fbdc0091007fd3fefa800520332ddad6d57bb72c9fb6f934faee0000000000001bfdeffefbedfff
  | 2, 8 => 0x48252030492031fd1f297f0ffe07f41fca7fc0ff81570210b7a0449e5f0080bff84108b23d253b897ab2dacf65becf7fccb3295b45cedcb272cbe4d3cbb8000000000000000000000000003fffffe0048803ffffffd524a9c75e57e1e73f0f12f94bf9f2cbf9c
  | 2, 9 => 0xfa3e52fe1ffc0fe83f94ff81ff057d5fcf9efc3ecbf72fffcbbfe7fff0213ffa654bfff0083fffc411bbefdefffbffff6ffdf7dffff7f11408424a811230580200b2c10400000000000006ff7bda3efb7fa3e8f94bf87ff03fa0fe53fe06d01ff835bffd027ffff80d7fffc21f
  | 2, 10 => 0xfffffffffffff797de7bafff7bffffffffffffffb41ad01c34d818c1706b407800fc05f01ac0020000ababde5bf8f7ef2fbcf65ffcf7ffabe5bfe5ffc5fea7f97ff93ff1fd1f29790fd207f41fca6800d203e8f94bf87ff03fa0fe53fe07fc1ffffff0024401ffffffea001480
  | 2, 11 => 0x1c5b00126850001f17000027182e0d680f001f80be035803f007fe8f94bf9fff1ffa0fe53fe6ffc7ffffffffffffffd27f29ff13fe0fa3e52febffd2fe83f94ffadff400000000000006db7b7db6fb7dfd1746b427912fd25f49ac93f92fff47ca5fc3ff81fd07f29f603f80
  | 2, 12 => 0x55d4c62dfc792797de302ffe7b402e0d680f001f80ac034003600715757bcb7f1efde5f79ecbff9eff5e57e1e73f0f12f94bf9f2cbf9caf2bf0f39f87897ca5fcf965fce5795f879cfc3c4be52fe7cb2fe73ffffffffffffda0d680e1a6c0c6a1a81e18c0f0e40210000410000
  | 2, 13 => 0xdcb76b7f5dfedfb27edbefd3fbbd795f879cfc3c4be40107cb28822bcafc286780e25f297f1e593f38000080403800020008205200f00ffd4c6fffc792fffde30fffe7b47d1f297f0ffe07f41fca7fc0ff8000000000000033a9ce1d524a1c7f47ca5a42f481fd07f29e003d80
  | 2, 14 => 0xc605870000000069a031fffffffffd1897ffffffffff5a23beefe7ef7f3f65f297f3e597f3800000000000000006fbe0001df7ffffffffffffffffffffffffffff75dbcfdafe76efd3beffee9ffde348f81ce761e24d293e3a597e395e57e1e73f0f12d04b29f203f80
  | 2, 15 => 0xffffffffffffffb7fefbeffffbfeefbf7bffeffffdbff7df7fffdffffab53fffe54bfff96d3fffff11fffffffffffff4625191c4939140000000000000de837947d80ff07fffffc6393c3fffffffab4d538ebcafc34c5e1a25f297f3c107b28000000a40308000000010002000
  | 3, 0 => 0xaf2bf0f39f87883020c8e041c8a000a0580003428000d018000018d5757bcb7f1efde047840be21ec000000000000012f94bf8f2c9f9cfffffff39fa78ffffffff965fce7ffffffffffffffffffffffffffc00000092a044800000002cb0411ffffffffffffffffbcf7fffef7f
  | 3, 1 => 0xffffffff5ffedfffffffffd3ffb8000000000000000000016fb2dfc45131892e0c48c1630c02cb0c11ffffffff3fff1fffffffffcbffcff3ff2ff9fff8fe83f94ff81ff000000000000002cb6b3d96fb3dfeb8adc3cc7e1a25e09773e507f29fffffffffffffffffffffffffff
  | 3, 2 => 0xfffffffffffffffffffffffffffff1fb97f8fff47fc1fee7fe0ffd3ffffffffffffffff2083fffc410000000000b9da00000000002977ffffffac1e780fffffff7f80ff06efbf7bffefffbcbef3dd7ffbdffffffffffffffffffffffffffffeababde5bf8f7ef2f90405ffc208
  | 3, 3 => 0xaf01e0f39c03897c8478f96478e000094800001680000258000005d5757bc86708e1e5f79eca591e39ff835bffd027ffff80d7fffc21ffffffffffffffffffffffffffffffffffffff3dffffffffffff7fffffffffffffffffffffffedb7f39ffffffffffffffffffffff13fe0
  | 3, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffe8f94ab079e03fa0fe51fe03fc1fffffffc3ff81fffffffff03fe0ffffffadfe7bffffffff5208a405795f879cd0084be52fe7cb25a23fffffff87ff03fffffff4806901ffa91fffd0f2ffffb447fffc26b
  | 3, 5 => 0xffffffd213a40fffffffd001a407f5fbdffafff6ff41fca7fc0ff815757bcb7f1efde5f79ec0820801f42885fc38f01fd03c21ff00f60ffffffffffffffffffffffffffff79df87dcfe7c6fe5bfe7ef2fff3ffffffffffffffffffffffffffe0000000000001964e596c9a5977
  | 3, 6 => 0xfebf7bff5ffedeb27acbe6d3cbbffff6b7ffffe97ffe4107fff8823ffffffc87e903fffffffe407f0000000003c007e000000000fc01f002a100003840000218400018407fffffffffffffffffffffffffffffffff685fb03fffffffd207bc1fffffffffffffffffffffffffff
  | 3, 7 => 0xfffffffffffffea13a80e689cb0190629520d1801a4068a0d801a03ffffdbfffffebffffff3ffffff95e57e1e43f0812f94bf9f203f80efbbf9fbdfcfdcb272cbe4d3cbbffeaf7fffe3dffffe4107fff0823ffffffffffffffedff7fff6ffeffffffffffffa5ffffffffffffe8
  | 3, 8 => 0xfffffffffffffffdbffcffedffe19a66b525d189100840001040003fffffffffffffffffffffffed10ab83c85bf8274f2f88f05ffcf1cffffffffffffffffedfcfffffce118468504d0080a6429a0c921a23ffffffffffffde047842be25ec1ff83c9fff8275fff88f1fffcf1c
  | 3, 9 => 0xffffffffffffffffffb4ffffff47ffffff9cfd3c7ffffffe800d203fffffffffedebffffffffffff38ababde5838f00f2fbcf65f00f60ffffffd317a68ffffffff041eca7ffffffffffffffffffffffffffffffffe86788e3ffffffde593f39fffffff7bfdfbffffffffbeffff
  | 3, 10 => 0x3ffffffffffffffffffffdb6fbefffd7e9ffff2f5fff8041fffe208
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb3081b40c64c3230c2e451c29000073800e1cd9c0e71c81c71cb7ffffffffffffc00000000000001fffffe0000001ffffffe0000000f03c00fc1ff80fc03f00ff81ff00781f871cf83c01e007e7c30fe7332cc206d03190e0700000e380000001ce003873600000000000000
  | 0, 1 => 0xffc000ffe0000fffc000fffe00061b87b8c5060de06f81ef217e137c3f03c7183e1ff0ffc0c1e780c7e079cff83ff3600000000000000f03c001800c00fc1ff00038e0006018000c0060060018007200e103c0f0000000003f07fc000e380000001c1c03e0300000071f003f8c
  | 0, 2 => 0xffc000ffe000003c0000f860000000000700f80000000007c00fe03c0f003f07fe0000000000000001ffe611ffc18c9fffe185ffff852f03c000000000fc03f00000000000000000000001c0e00001c70003fff003ff83003ffffc03fff8001e078003001801f807e000000000
  | 0, 3 => 0xccb3ef1b5cfff00000000000000781e000c006007e0ff8073c7e10000fffc007fffc000fffc0007ffffe7fe03f01ff1ff87ff80fc007cfffffffffffffc3230c2e451c2907800071c000001e00007c300000000003807ce000000003e007f01e06001f801801f83e001ff1f840
  | 0, 4 => 0xfc31803fc3e43be0ec603f0399787e740e3e60e621189d02081d3bf2fc200000003fcfff080e380001e07e1c73e0f007801f9f0c3f9cccb3081b40c64fb3f0c2e7dfc29781e73fe01e0de20f89cfe07e3373200006d00003ecf00039f78000000000000000000000000000000
  | 0, 5 => 0xf03f0e39f078000000000000000781fb80000001dee77e800000000000000000000e0700000e380000001ce00387367038000071c000fff308ffe0c64000000000000007ffe0000000007ffff8000000000000003807ce00e003803ee07f41ffffffffffffe0000070000070c
  | 0, 6 => 0xffc000ffe0000381c000038e0007ff8007ff06007fff8007fffe10000039f807ce6ce0738e7ee3ff5a0001c000380300000070000070cccb3081b40c6400000000000000000073800e1cd800000000000003c3f03ff1ffe1c00000000000001fffffe000000007801f80000000
  | 0, 7 => 0xffff1f1fe0fe7fffffc707fe039800073f00f9cd80000000000000332cfbc6d73fff0c8c30b91470a5e00001f800001f838001ff1c0000f03f7e39f3fb000000000000006018738c0e7cd8000000000000003f0fff9ffcffc0ff03ffffffffe01801fc0fe00e0078007f03ff83
  | 0, 8 => 0xe7001c39b000003800003867ffffffffffff81e007e7c30fe73fffc63ff8f1931f8c71bf1c71a5ffffffffffffe00000000000000fff308ffe0c64381c000038e000000073800e1cde3f18e37e38e34bfffffc0000003ffffffc0e38001e07801f83ff01f83fe01ff1ffe0
  | 0, 9 => 0xc030001800c00f81f000e78fc201e278383901f19f8e7e0f1e7e0c43f0ffc0f801fc0ff03fc01f803e6699efc97e73679b9e7a375c7adccb3081b40c6400000000000000781e007e0ffc07e01f80000000003c0fdf8e7cfec0f003f3e187f3980600030018018006001c803840
  | 0, 10 => 0xf03c000000000fc1ff00038e00019a608725180002600820c100203c0f003f07fe000ff03fc01f803fe078003001801f807e01c803840ccb3080000000c3230c200000007e5f840da06327e01f80000000003c0c5f8e0cf8cef73b17efbf16399661036818c879b9e7a375c7ad
  | 0, 11 => 0xf03ce7fc1ff9bfc1ff39ff8fff6800000000000000000007000e00300c0006003000000000000000019f67f1f7bf8f987c61fdf8e3fde0c030003000603b1c0c0e3cfc08781e007e0ffc000000007c00fe003c0fc38e7c1e3f0ffc0c1e780c60000000000001ffffffffffffff
  | 0, 12 => 0xe4bf39b0000000fffffffffe0007ff00007fff8e37fffe34800039c0000000e0738e40e380007f9fffcffe7fe7ff9ffe37fc7bf0fc31803e0064fffffffffffffffff9f7fffe7ff8000000000000003f0fffffffffc0f803fff1c7ffff97e100000001fe47f840000000
  | 0, 13 => 0xff3ff00000000ffc3ffc00000007fe1807ff00307ffe0607fffe043fff003ffffe0000000000000001ffffffffffffff807e01ff03fe0f03c00fc03c00fc03f00fc01c6007800071c00001dee0007df70003c3f03c0000003f0ffc0c0000000000001ffffffe0000001fffffff
  | 0, 14 => 0xf03c00fc1ff80fc00000ff800007f9ff87fcfffc7fe1ffe7ff0fff3ff0003ff80003fff0003fff8001fffe31ffc78c98fc638df8e38d2ccb3081b40c64c3230c2e451c2919a00072500001e6e0000dd70000cd33df92fce6ce0738e40e38e5bfffffe07000f1ffffffe00c001c
  | 0, 15 => 0xfff308ffe0c64fffc000fffe0007fffff81f003ffffffff803f007ffffffc0000003ffffffc0000001e1f9de38f9f3ff87fe060f3c063ffffff00a001bfffffff002e0068781f871cf80001e007e7c30fe0332cfbc6d73fffecffbef9f7fefe1e07efc73e7f607801f9f0c3f9c
  | 1, 0 => 0xc0300030006003000c0e041c087fffff81f003ffffffff800000003c00038e7c0000f00003e187f01ffffffffffffe07801f800c001cfffffffffffff03c00fc0000386000000000000000000007000e0003c0fdf8e7cfecef73bf7efbff7a000001febffc80000001ffa3ff2
  | 1, 1 => 0xfff000ffe0c00ffff000ffffc20060180018003001800607020e043c0f39c0000003f07fce400000001f87ffc7fe0fe07f81fff0fff9f0f03f0038007803c00fc006000e7fe00000000007ffe00001c70000cd33df92fce6c1303cf46080f5bfffffe36818c9ffffffe0000000
  | 1, 2 => 0xf03c00fc1ff80fc03f00ff81ff07fff847fffff2000000000000003c0f0000000003f00fc000000001fff811ffc1809fffe205fffc042fcff0f1f60fe7ff3ffc3e7dfc39e058040c206026011801020801083c0fc38e7c1e00f003f3e180001e1f81ff8fff0ff87fe07ff3ffe3
  | 1, 3 => 0xf03f0e38006003c00fcf861c0800000000000001c0e00001c700000033dc007ce6c0003cf40000f5bfffe31ffc78c9fffe38dffff8d200000000000003800e000000000781e000000000000000000000003f2fc23fd7ff93fc8ff0bff47fe5ffffffffffffe0180078304078c
  | 1, 4 => 0xf03ce7fc1ff9b381ce39038e396ffffff800e1cdfffffff81c71cb7c0f003f00f003100c403f007180007ffe003fffe0007ffe0003fffffc310ffe3060fffc0c4ffffc48000073800e1cd800071c80001cb7c3f0207183013108c40810400841e0601c73e0c00780181f0c3f90
  | 1, 5 => 0x334c10e4a300004c010418200406018007c0ffc07c01f007fc0ff803f0fff8ffc1fc0f003f3e187f39fffffe3081809ffffffe0820042ffffff1fe0ffffffffff07fe03f800000000e1c01c0070001c01c803c0fc00c701e00f003f38107e39fffffffffffff8fc7ffff8e3fff
  | 1, 6 => 0xcf7001f39b0003fff0001fff87807071cf80c01e001c7c30fe30003ffc007cffc0003ffc0000f7fffffffffffffe09802083040080fffffffffffff00000000000380000000000000001fe07f803f007ffff003ff8f003fffc403ffff18000000000387007001c000700720
  | 1, 7 => 0x304c0704203833c1cf01038e010f800007e0f9c07e007007fc0fe8332cfa06d731f30c8c3eb9147ebdfffe31ffc78c9fffe38dffff8d2ffffff000001bfffffff000e006801e73800ffcd8001f9c8000ffb7fffffc0000003f00fc000000001806001f03f8018006001f803fc0
  | 1, 8 => 0xfc3ff1fe0fff03fc0ff07fe03ffffe007ffffc07ffff807fffff83c0f003f000003f00fc03fe00001fffe11fffffc9fffff85ffffff2f03000fc00c00fc03000ff81c20781e707e0ffcc7e01f9c7fc0ffb3fffffc7f831ff1ffc7fc11f80bffffe300000001ffc7f8c0000000
  | 1, 9 => 0xc7e31c6fc71c697fffff8da06327fffffff228e1483c0fdc00000000f003f0000000000000000387007039c00071c7200fc3ff03e007ffffffff07fe03ff87e078e307c3fe1ff8183cf018ffffffffffffff1f8c71bf1c71a5fffe31ffc78c800000000000000
  | 1, 10 => 0xf03c00f81fc00fc03f00fc01fe07f9ff87fcfffc01e007e7c30fe700000000000000e0700000e38001ffe7dffff9fffffffdf7fffff7f0000e70000000381ce39038e0000001fb800f9fd800077e8000fef7c0f003f07c003f00fc03fe07f01ff9821ffc6001fff8209fffc080
  | 1, 11 => 0xffc318ffe0064fffc0c6fffe00900000000000001e6e79e8dd71eb7c3f0207183013f0ffc0c1e780c7ff81cffff8737fff9c73fffc72dfff008ffe0c04ffff002fffe0217fffff8030003fffffff800f000c00fffc007fffc00038e40000e5bffffffffffffe7039c72071c72d
  | 1, 12 => 0xffffffffffffff8781f871cf83c01e00007c30fe03fffc63fffff93ff8ff1bffc7fe41807c1c63e0f006001f1f083f9cf03c00e01f000fc03f00f801fc07ffffffffffff80000007c00fe03ff0003ff80003fffc30bffff0a5f9fe103ec18c98e46385c8a3852
  | 1, 13 => 0xfcff0f1f60fe700000000000000787e000e307c07e1ff8003cf01803c0fdc0e001ec0f703f401b803a00000000000007038000071c000000000fc1ff800000000ff81ff00000007fcfffc00000007ff0fff03c0fc3807c0600f003f3e007f19e0780e3801f07f83fe020f1c061
  | 1, 14 => 0xfff308ffe0c64ffff0c2ffffc297ff98400000007fff86101c70003c0f003f003003f00fc03fe070801e07e1c73e7f07781df9f7c3fbc0fc3ff03e007f03fc0ffffffffff87fff8e307fffe1ffff83cf01fc0000000000003f07fce7fe3ffda0001ce00387360001c72000072d
  | 1, 15 => 0xfc3ff034006403fc0ff0050009001fff800e1cd8001fff80001cb7c0f0000000003f00fc0000000000001ce00000007039c720000000fffffffffffff00000ff000000fffffff800003ffffffff8000007fc0f003f07fe03000c003f007f81fffffffffffff88462040820042
  | 2, 0 => 0xf03ffe39f07f03c00fff861fcf8781f871cf83c01e007e00000000c0339f907ce6cf073ce46e38f5be1f9de38f9f3ff87fe760f3c76f0000070000383381ce01038e010fffffffff06320000000000000033fcffc6f831ff0ffc3ff91ff0be19061006800c8064018400a0012
  | 2, 1 => 0xfc3ff03e007f00000000000000781e007e0ffc01c0070001c01c803c0fc38e7c1e000000e00000e19e1f81e38c1f0ff87fe060f3c063ffc000ffe0000fffff03fffe031ffe1f87fff83c7ffe07e7ffffe703c0c038e001800f00303e187021e078003039f01f807e01cf03f60
  | 2, 2 => 0xfc3ff038007803fc0ff006000e0000007ffffff80000007c30fe700000038e7cfec0000003efbff7a0681ee014003601b807a005c00df03c00fc1ff80fc03f00e401c207fff8c7ff1e327ffe0007fff0000000003ffffffc0000003fe07fc1fffffffffffffffffffe0000000
  | 2, 3 => 0xfc3ff03e007f03fc0ff007e00f801fff800ffff800007e0000fe73ffffffff8f1ff1ffc7fff1ff1be1e0601c7000c077b8181f7df810fff3f8ffffc7cffff0fefffffef0019f7800e7ff8001f7d8000fdfc3f0fff9ffcffc0ff03fc6ff8f7e0601efc13e73671b9c7a375c7ad
  | 2, 4 => 0xfffffffffffff03fc0ff007e00fe659840da063263f18e37e38e34bfeffe3ff7fff3ff8fffbffc7ffc000001fffff000000001fffffe0000000fc1ff9b0000000ff8fff6f800007e0f8007e000007fc0fe03fffc200000003fffff080000001fff801ffc1801ffffe01ffff840
  | 2, 5 => 0xfffffffffffff00000380000386781e007e0ffc060018007200e103fffffc7183013ffffffc1040085fffffe0000001ffffffe00fc01ff03c00fc1ff80fc00000ff81fc07ffffffffffffffff8617fffe14bfffc7fff8ff9ffffff1fffff1e78060003039f01f007c01cf03f60
  | 2, 6 => 0xfc00003e00003bfc00003fe0007fe0007ff000000000000000000003003c018001c00f000c0078006000001ffffffe0000001ffffffff03c00fc1ff80fc03f00fffffffffffff81a00327ffffff8028004bffffffffffffc0c803080140025ffffffffffffe07c018c00e0012
  | 2, 7 => 0xf0310e38306003c00c4f861c48000070000e1cc1c0071c01c01cb3c0f0007003e03f00fc001e000c1e07801f83ff01f87fe07ff3ffe3fff308ffe0c6403c00c0f861c08781e0000000007e01f800000000332cfbc6d73fff0c8fbef9147efe000000000000077b9dfbf7dffbd
  | 2, 8 => 0xfc3ff03079e031f81e007e0ffc07e01f8001c01c83c300007180003f0f00001e780000001c000380300000070000070ccff3181be0c64c3e30c6e471c2907e18c01f003201f00630038004bfffffc0000003ffffffc1e780c7fffff1ffff8f98fc63fdf8e3fde
  | 2, 9 => 0xf03c00fc1ff803800e00fb81fd007c1fc71ef83e01f007f7c38fe7bff0003ff8f193fff0003ffff1a58061ce3039f37f03fc73cf1ff6d0000000000000381c000038e00000000000000007ffff807fffff83c0f003f07fe03f00fc03fe00001ff8611ffc00c9fff8185fffc012
  | 2, 10 => 0xf03f7e39f3fb381ce39038e396fffffffffffffe011801020801083f0ffc0f801fc0ff03fc00000001f87fe07f87fe77f9dfe07fc73ff0bc08fc5ff84fc23f02ff91ff1781e00700f8007e01f8000000003c0f003807ce03f00fc03ee07f41fffffe07c00c9ffffffe00e0012
  | 2, 11 => 0x3cff001ff9f0003f3f00003f7800073800000d800e01c80070037c0f003f1ffe1ff00fc03fe7ffc7e079cff83ff37f807e01ff03fe0f03c00fcbff9bfc03f00ffafff680000000000007d9ff7df3effdfc3f0ffc0f801fc0ff03fc01f803fe07801f83ff01f807e01f003f80
  | 2, 12 => 0x1c380381ce00038e39007e1ff81f003f81e007e0030007000039c0070e6c00000e00000e181e07e1c73e0f00000071f003f8c0f03f0e39f07803c00fc000038607e1fc71ff83e01f007f7c38fe7bffffffffffffff0ffc0c1e780c7e1f81e38c1f0e00000000000000
  | 2, 13 => 0xccb3081b5cfe4fb23ec2e7d1fb90781f871cf83c01e00007c3000003c0fc000700600f003f00000e18000000003800000000000000700ffc000fffc380fffce00fffe390787e047e3ffc27e11f817fc8ff880000000000003fffff1fffff1e7e078000000001f807e01c003800
  | 2, 14 => 0x1c60f870000000079e031fffffffff00007ffffffffff00033ecfe3ef7f1f00f003f3e187f3800000000000000007ffe0003fffffffff1b5cffffffffffe7dffbfe659847dafe3261918617e28ff48300f800c701e00c003e38107e381e07e1c73e0f00000001f003f80
  | 2, 15 => 0xffffffffffffffb3fefbe7dffbf8601f3818e1fd9d8e77cf1e7fcf7ff0003fffc003fff0003fffff01ffffffffffffe0600181c0838100000000000000fc03f00ff81ff07fffff8e307c3fffffff83cf018c3c0fc00c001800f003f38107020000001ffc78c80000001f8e38d2
  | 3, 0 => 0xf03f0e39f07803000c0e041c08001e0780007c38001f818000018c00039c0070e6ce0038000e00e40000000000000007801f9f0c3f9cffffffe39f078ffffffff861fce7ffe73fffffcdfffff9cffffffb400000392fce6c00000006eb8f5bffffffffffffffff9c73fffc72d
  | 3, 1 => 0xffffffff5ffe4fffffffffd1ff9000000000000000000007ffffffc00039c0070e6ce0738e40e38e5bffffffff3fff1fffffffffc3ffcff3ff0ff9fff8fc03f00ff81ff000000000000001c0e71c81c71cb4300c038c7c1800c00303e107f21f97fdffebfffffe7fff7ffbffff
  | 3, 2 => 0xcfb3fffbdfffffbffeffffffffffe1f807f8fff07f81fe07fe0ffc3ffffffffffffffff0003fff8000000000003fffe00000000003fffffffff001c380fffffff03803906659f78dae7ff9c0e71c81c71cb7ffffffffffffcef73bf7efbff7a0001ce00387367038000071c000
  | 3, 3 => 0xf00e0e39c01803c0038f8603860001ff800003f800007f8000007c00039c0070060e0738e40000e19ff87ffffc00fffff81fffffc01fffffffffe0c64fffffffffffc297ffffffffe1cdfffffffffff1cb7ffffffffffffffffffffe187f39ffffffffffffffffffffff03fe0
  | 3, 4 => 0xffffffe39f3fbffffffffbeffdeffffffffffffffe0ff9cffc7ffb7c0f0000070e03f00fc000e00e41fffffff83ff01fffffffff03fe0ffffff001c39bfffffff00000000781f871c000001e007e7c300003fffffff07fe03ffffffc0000001fff81fffc1f0fffffe07fffc063
  | 3, 5 => 0xffffffffe3c64ffffffffc71c697e5f847fafff27e01f807fc0ff8000039c0070e6ce0738e40000001e00001f838701f801c01ff00720fffffffffffffc3e30fefc71fef6799f87dcfe3c61e187e7e30ff73fffffff07fe6fffffffffe3ffda00000000000018646185c8a3852
  | 3, 6 => 0xfcbf08ff5ffe4c3230c2e451c297ffe007ffffc07ffe0007fff0003ffffff807c003fffffffe007f0000000007c00fe000000000fc01f003f180003c6400031c60001c697fe1fbffff9fdfffe77efffffef7fffffc6003003fffffff9007081fffffffffffffffffffe071c72d
  | 3, 7 => 0xfffffffffffffc003000e401c20180600720f9c01e007800dc01e83ffffc3fffffe3ffffff3ffffff81e07e1c03e00007801f9f003f80cfb3f8fbdfc7cc3230c2e451c297fe073fffe1cdfffe0007fff0003ffffffffffffffc8ff0bff47fe5fffffffffff01ffffffffffffe0
  | 3, 8 => 0xfffffffffffffffc3ffcffe1ffe19a67bf25f9cd800000000000003fffffffffffffffffffffff80000001c000380307038070071c70cffffffffffffffffc0fcfffffce018078704f80c006001e0c101e33ffffffffffffce0038000e00e41ff81c1fff8031fff8071fffc70c
  | 3, 9 => 0xffffffffffffffffff00ffffff07ffffff1cf83c7ffffff80000003fffffffffc1e3ffffffffffff380001ce00387007039c720700720ffffff0300060fffffffe041c087f9ffbffcfffdffefffefff7fff7fffffc0070063ffffffc0000e19fffffff7bf8f9ffffffff8e3fde
  | 3, 10 => 0x3ffffffffffffffffffff91470a5ff87e1fffe0f1fff8001fffc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 466 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 466 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 466 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 466 then wireAt i else 0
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
  | 6 => 24
  | 7 => 480
  | 8 => 453
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe60ac5c9df086f57c04adf53b87ab5ffabf2865ea09886859cf5b1a594198c98817046577f6e43217616467e753841ca7334eee967daef105dfae2735cc735da4b70be984ace63f94ab601c34777de273c7aaa553a7f170219c4f59500202b1a
  | 7, 0 => 0x22ee67972240ad0f21944118215c1ba820a29e1c201c7a39200418631fbbefa61ebb6f221e107f421df8bd821caf01861c463f541bf5e1041b82ae311b0dfab41a8af6b41990eb471935201219011df918de981817e67a601720c06616d9da4614a557e0147650d01402418613d4756313a9910b137d159a134569fd13139ec7120d0f3e118cbf2910c14a931097216f102d253b0ff546020fac48fb0db707c50d69f8b30ceb56ca0cd661dd0b9a2f320b5a9d9e09d207ff098bc15f097dd11a08730c6c085814c607c4f17b0796f16d076010980653c13a0628d9b005b2248e05adbcb60587632c04d91a4101f097fd01c0a2e7016fce030169303900d5e712
  | 7, 1 => 0x406ff8b64062af314002a0673fef207d3e1b6f9e3e1a552c3e06d4c33e02b9c43da1925e3d6d90453c5a87423b6da7023a5d83a83a3ac48d395d73d23854ffb33812d84c3702fde2356cfdb33550415f352f18a334a481ec347febe2341521d833a87e5b33a2557d3362da7f3315346132a90edd30f9a46630be6335305d900f2fa1bc442f91b0f82f817f762f3605002ddb2bc12dc2dfc42d81fb0b2d0125432c8ff57a2bb7946e2ba14e5f2b6264c42b41ce8e2aff220d2ae907422a9d14172a887ea82a55399d2a3bebea2a2fc9032a205bc929e3487529aa0b90299a107d28a985ec26bde4b6265d76572604191425b8ea7e24a340dd2355f38722f79af4
  | 7, 2 => 0x6341eb646333ab2062c734b961c56d4a61c4ca0961b8fef3617bcd026075211c601628c45f8fb3395ee1b02f5d6ec2905ca311955af6fac45acaf7bb5aa9b1995a659f515a228bb459b50b9859927b0c592102925886daca582d2a595783654a5717cb635653ba90563c194055e5f96d5554c4da547ddd8e533f520a5205269551f23d3a51b27c0b50c39b6d508cb8124f7f80cb4f794c924f3dc68f4f0792e54eeea47a4e04f6154d4b12744cafc42b4c63eec04c30b8a94bd606374bb74f5d4afd84554ac9823c4aa803464aa6d886499828dc48a7e7ea48a6f8554898db16485aadf04654c25f4490c7e943496254420d370441dca50e41ba6c9040f555e2
  | 7, 3 => 0x848f9194847892e484554d61840328a083b5fb24831e33548278ac338278101e81f1649780b0623380761e007f7740317f6a8b597f22958b7ebd748f7e8efe007e0554697d6d98b07d5281f57cfd474b7c0430ef7b917a6e7b6994847b694c667b4e07a07b4b0c7d7adfc5867878a239786ac26e78273e6277c4337b7532dece744b2fc6737a60f9731b1b1d7318b350731197eb72c706b57201586d71d8beea70bc95de6ff10ca46e33bcc96e295eb96e1597c36e1219f96def1a866d5bcc216cf2899a69c6793a695fc0e769507cea68aea17d6810395f677801c766cf6d4966411bde65a3f96a64e7d4c5640b0b2163e0daa363d7187c63bcc12c639ff5ea
  | 7, 4 => 0xac9d4b7eac5bd2c7ac013418ab8d39dcaafa63baaaaa1b96aa2adcf2a8d2b317a80442f3a7a3524ca776da72a743bb96a610798ba5131d6fa454e127a1bba7cca1a089eca178475ca0d8e4b1a05b11eda000a7f39f9ed0dc9f68ceb49e6f7e709ccc546a9c1cda999c1303029b18e12d9a74c3bf9a5d01ff9a552cae9a1ae87b98c4220c9894595f98053683976f9bd897332a1495100f309334d6a191b13f589113a2ba9110fd6590faa9729058e3418fef2ab18ebf99038dd20ff78dbcef368d44168d8beaeff78b5b99858abfe65b8a994e4389e1cbbf8978ff7f88abae2b885af1e187ef607b8698f625867edc2c86573f7f85c6b46585c5752985325e86
  | 7, 5 => 0xc861f688c7cdd10dc6a88217c639282cc55a2346c5321e52c4d24d9cc4a68e92c45af3f8c410931bc4009111c362495dc2c952b6c2931cfdc24e5a2fc1609695c0df66a4c0d4ca20c07bc497c047c27ec03d8b37bffec577bf9f4a40bf96f89dbf2e94b3bf153675be4ed748bd816734bae5d9d9bace1b3bba9b00b4ba7e2584b9b7c4beb97e3405b82b3bc2b804af12b7df36a2b7ae08a2b777c4cfb710088cb69d1d95b69d0daeb655174ab5c738d6b58c4533b4cd11d0b3cbc3e5b3bb369cb398956eb3615525b357b0b5b34f9867b2de4f3db2998481b288bb04b26d1c33b1c24a7fb12b8a76b1085c93b0424f3cafd126deafac493faf8218c1adc0bf04
  | 7, 6 => 0xee587d50ee28c7bfecb0f16cebcdba36eb3b1900ea8c0135ea653816e9605b10e85b1d81e7f9e7d9e78defcbe68b6b72e5d3c32de5609873e52a800ee485ba91e3d9d697e34f45a2e3240b5ce182e072e1816912e1693461e02ea024e01c9ac7debad3e1de2370f6dcd3cf97dca5f28adc9f5b07dc6e1d31db73c42adb316b99dae8fa02dad0c3ddda208f12d9ec8cf9d9bfef42d969bdaed92f797bd8c02ba6d8643c99d72631afd6da01e5d5539fe6d529c304d43ee6d4d369f51ad354e00dd322fe80d271b2e9d02833bacfb46350cf1ff9efcefa6598ce59e5b8ce143b7dcd3d5fe9ccfc7b30cbbbebbaca265cfdc952a32ec94815a8c926dd4dc87414b8
  | 7, 7 => 0xfff26507ff9c6b08ff8fe190ff39d38cfe101df5fd6e4288fc5978d2fb26338dfb1a78f9faf0487bfabc890afa92fad5fa63eaaef9fe96e8f98c8aadf97b01bbf93d1cfff72cb833f5e477fff494a606f48dc47df431bfd3f3d57e77f3730772f2967310f264f621f19545e5f09dda25ef964aa5eee22cbfeeded269ee5d5774
  | 8, 0 => 0x2603f20d2406283b2337f35b227957f720e76f1520d53b2f1f1de2f31e57e5a11d6cc1251bfa5e071aea0a4d1a8a871e1a300a0519d9378519cec22118391aa4180f4c4a179e92531795e897176c4d79168f19c115c9f8f4159d845c13d5d67113753dcd13741cbf1365c6e612afea6012a47fcd12859ef0120d0f3e11f56dd81134d98b1133706110fb98ac0fccaf800f3fa5900f0eb80d0e0815b50dd52f760db707c50c773f860c0d30c80b22bf1c0b0609310ab35a530a944c7d0a7c280e0a79ceff09b19a3509362f25090539cd0833f08107601098074f616d06f173f90542e9eb04d92638039fa6b50335e21d02aad2c501dbcf080028e6e6002734cd
  | 8, 1 => 0x4506208844a1f9124464ac9d43007ac44273a13c426ce24241dca50e41bedf3841a5e61041579f7d41270551404bf1993ff68f7c3f3c68383f2081f13edf9d383e8e344a3e1a552c3dd5d1c13d4653de3cecc7523ab903833a2a2818394fb8b4378e462f377bcee3376d5ad836c21e2336b8da2f36749073362acaa03517af4534fe295634f24128343d60ba340a2dc33380ffa732c05553326090e2321af59831e4c1ee31caa44b3152d1b930f8a76830be63352e8161812de250752d35ae4d2c54b4db2bf00e342badc3472b6edaf12b61d0852a92cbe42a709c152a2fc9032a134ad929c14690299e18fb2946da2728c93b4a281f543527b71d74279ec662
  | 8, 2 => 0x68cac957687be4eb66d67f936633c4bb661c891c64fe0ced6417eb2363e0daa362e4a824623d59bb61ea5a3f619f9a7f619d587e61437d3a5faa0f485f8fb3395ee1b02f5e46c38d5dfdfb1f5ccd19515a079d6d58f2430658d9d4175709eed657071c3856cab36256bc14ea562090c7561ff84d55e4d37255ca6f1f54faa4b654e37b6a5443a88853a138d5536d36bc5288adbf5259d3f651e8ca484fd5168d4fb656414f0792e54d8b8bdc4d625a1e4d1f0d0a4d0926484c976bcf4b8bd0864b7de2204b68370a4a46c8134a0285d2493fdda948c49ed048812873485d335648262bfc479eb2bf475dbbe84751ba5d4732c7a146710d20465b3de545189047
  | 8, 3 => 0x8a80765f8a31c075890870db878bfb77873abcfc86ef7c78863dcb3484bd3283848e73398451120283f51b858335bccb80f86743805cdfa17f4e6f717d7af2fe7d5434c97cd1c3137bf5a68f7be7163e7be224367ba151157b9511f57a915ed17a7d51517a73dcc579eed83c78bbf1df7761408c76f5200b76deaa6d769239d87656ba3b7635e8197610422375d9148e758352767546e97a74c2d76b7432ac4a73f5bfea73c806ee731197eb723112c2712eded370c409cc709f29e0709007b36ffb47d66ff842d26fdeeb236ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16be59fe46b6945db69dfb63469a020e96992b6f76990f250698f193a6905f1de
  | 8, 4 => 0xb0e8a55db0ba412eadb40031aba72f48ab2d49f4aa83b7faaa179779a9e83c70a9950cc8a920f00ca9167427a8d2b317a8c21fe0a87d0737a7b45779a7a3524ca7451c10a6132c8fa3ba6c7ca390573ea31aba40a2856c09a1f93924a17540dba0580e3a9fa8003b9ea809f79e7fde839e2ebeaa9d88b8ae9d7dd3be9d74f3089d5b548d9c702a6a9c5257c39c2db8489b2729919af4a6149a74c3bf9953801d98c4220c983b62c4973ed5bb971576b395cf9faa95a5e40293ed392e92e93b1e92bfea17924c0e4492271bc391c9ae47909790b6904481bd8ef665cc8ed83cbc8e6174548dbb17a38d7050208ca08ee28bfe1f158bf9ac1f8bd5dd3d8b313f37
  | 8, 5 => 0xd12c9509cfb0dd63cf2bfc21cf23b8d0cee4c0d7cdfdc547cd087d4bcbf8a2e1cbed43b8cbc2a3a1cb56f0a8cb4cce92cb4cccc0cb166e46caea6e3dcad798a1cacc134fcaada87dca247a61c93813c2c8056c20c7b2b977c78ef939c74fc98cc749d4ecc5d12534c56e85b2c397ce49c2f82f95c28895cfc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c15abd81c1162fb5c0df66a4c03d8b37bf932072be9151c1bca76cc7bc61b383bc493651baf6b536ba15e17db988c5cfb969bc70b903213fb8d96746b8c5c946b8a6039ab87c35b6b6c6f64cb54ee1f2b5416367b4cd11d0b3a73663b36f1e86b2f317fab24b7788b1b9b89cb1b1756eb1835a13
  | 8, 6 => 0xfad91c3efa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f6b1a46cf65a6128f589f083f52384d6f4ea3e47f4062968f3f7ad9df3481209f2d2750bf2721ab8f1b3c92ff1585dc2f11ca230f0cb414af0ca0198f09436ceefced22eef56e089ed407379ecbf1979ec49cb77eb937f53eb6ceaeaea6b2033e9b0e5b2e9ac4e8ae7484ecae682d354e548998ee4f1973be3e7eb29e1c2d238e0dfeec2e04b7191dfdc66f4df995cf2df7e4a35df632782dec9a6b6de6d29c0de2301cdddcd7784dd4e61d9d9ce1a0cd8bf007fd8a178c2d85ec19bd843c6d2d7f1c289d70629ebd64c5e49d62fefc9d56e1b5dd4950c5cd3803890d2ef3c3dd271b2e9d170931f
  | 8, 7 => 0xff4ee851fdae81a5fcb2d280fbb7c077fbb07c3f
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6c2f82f95aa179779a31aba407b9511f5475dbbe8227957f719d9378512859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2102060053040b100690000108103002982059430480000a608100108103c21824000053040b0860900650c1200c41824018830480000840818014c1020021020600430407086090000108103c4182400d432080400a608100108103
  | 7, 0 => 0x2004144000000001800061010000000400018404006a08080000001000000040042040c00860808000000000000007804148000000001800000010000000200000008000000100000003000000000000000000a608100000002000000060000000800828800010c1010001c20200320404000308080000003
  | 7, 1 => 0x14200004144000000001000000010021820200000008000000000108103000000020000000000a6080000021010002020000048400000508080016101000000040000840400050808000a1010000000600000000000000000000003001882000003840400a60810000e1010000000600008400000000180000003
  | 7, 2 => 0x11820000000000000000080006101000000060000000c0000001800000030000000400008404000000180000002000982000000000800000008000e1000000000600000004000b08080000000000000020003840000000000001610100024200000184000000001000061000019020000000000000000100000002
  | 7, 3 => 0x200058400008408180012101861a8402004304040000001800000000002420200048404000000180000002c418240000028404000908000000002000000060000000c0000000800000000000000000000004000108080000003000000060002840000800800000e1010020020000130400000000000000002
  | 7, 4 => 0x1882000000000c000000000000003001a82000000000c000108080000001000000060000000400860808000610100190200000000000000000800000000021820200430404000000180000000000000060000000c0000001610c120000000002000184040001080000000020011820000000000000000000000002
  | 7, 5 => 0x2182020000000c0000001000000020000c20200320404006a0808000000000000004000000040000000800061010021020600038400000000000000003000000040002840400010800000000000000004000000000000000800000020000c20000000008000000180012101000000020000000c006408080000001
  | 7, 6 => 0x60000000328609000000a10100000002005304080000000800000030002c200000084000000000800021010020a200000000000001080001051000002c2000000000c00000008000a1010001420200000004000000180000000001a8202000384040001080800000030000000200000000008008000000003
  | 7, 7 => 0x1c202000484000007080000000020000000600320400000000180006100000000060001840400030800000a1000000000600000004000508000012101000000020000000c0062080000000020000000600000008000b080800000030001c20200008400006a08000000003002982000000000c006408000000003
  | 7, 8 => 0x20043040400000010014c102000000020000000c00000008000e1000002c2020000000000050800000000300000002000000040003080000121010000000200430404000000100000000000000040000000c00000010000000000182200000284040000001000000030001c20000350400000000180012100
  | 7, 9 => 0x1c202000484040000001800d410000004200000000080000001800000000000000600000000000b080000000030000000000320404000508080000000000000070c320804000000180000002000000000000000c000000180105100002982040005840000000010010c1010000000000530400000b08080016100
  | 7, 10 => 0x2182020000000c0064080000000010000000600008400000708000000002000000060000000800000018000000300024200000000000000001800c110000000006000000080000001800d4101000042000000000800000018014c1020019020200000008006a08000002101000142000000000c000000180002101
  | 7, 11 => 0x42000041440000070808000210100000000000000000000001800000030001c2020000000c0000001000000010000c20200000000006a0800000e100000000020000000c00030808000610100000002003504040000000000000000000000200304400008408180006100000000060000000800000018000a101
  | 7, 12 => 0xc2000000000c000b08080016101000000040002840400050800000610100210206000584000080080000000030020a200000000080000001801051000000000400000004000508080000001000000040000840400068800000e10000000004000000080000001801001000001420000000008000000180000000
  | 7, 13 => 0x1c200000000080000001000000010000000600310400000708000000001000000060000000000800800000a1000002c2020003840400640800000e1000002c2000003840400260800004c1000000c2020000000c000308000000002000000040000000c0000001000c41000001c2020005840400000010000a100
  | 7, 14 => 0x1902000042040c000000000000003000042020000840400090808001610100000006000000040080080001051000000000600000004000000180000001000242020000000c0000001800121010002c2000000000c00640800000000000118200000584040000001800000010029820400008404002608000000000
  | 8, 0 => 0x40000000000000000000000300000006000000040000000000000030000000200058404000000180000001000000020000000000000008000000100000002000000000000000000000000000000600000000000000180000003000000000000000c0000000000000020000000600000004000108080000000
  | 8, 1 => 0x2c2000002840000000018000000100000000000000080000000000000020000000400008404000000000000002000000000000000000000008000000300000000000000080000001801051000001c2020000000800000000000000100000004000584040000000000061010020a20000000004000000080000003
  | 8, 2 => 0x2000000000000001800000020002c20200000000000708080002101000000020000000800000018000000100000000000184040000001000000030002c2020000000000000010000000100000004000000040000000000000000000000200048400000000080000001000000020000000400000008010c101
  | 8, 3 => 0x6000184040000001000000020000420000000004000000000000001000000000000000400000008000610100000000000000040000001800000030000000400000000000000000000003000000060000000800000008001210100000002000000040000001800000000000420000000008000000080002100
  | 8, 4 => 0x20040040000000008000000100014202000000000000000800c410000004202000000040000000800d41000001c2000032040400000008000a1010001c2000000000c0064080000000030000c200000000000007080800000020002c20200018400000000000000003000000060000000c000000000000001
  | 8, 5 => 0x2000000000000000800000000001c202000000040000001800000010002c200000184040000001801001000000000000058400000108080000001000000020005840400000010000e100000000020000000400070800000210000000006000000040000001000000000000000400400400000000180006100
  | 8, 6 => 0x40040040000070808000000100000004000000080000001800000020000000600028404000000080006101000000020000000400030800000000100000000000484040000000000000000002c2000000000000000010000e10000000002000284040000001800000010000000400018400000000080000000
  | 8, 7 => 0x20000000800000008000000300014202000000040060880000000000000420000430404000000180016100000000020000000000000000000000300218202000000080000000000000010002c2020000000400000000000000200000000000000040000000800000000000000000048404000000180000003
  | 8, 8 => 0x142020000000400828800000000300000004000384000000000000000000000000200000000000000100006100000000000000000c00000000000000300000006000000000000001000000010020a20000000008008288000000003000000000000000c0000000000000000000000200000004000b08080000000
  | 8, 9 => 0x20a20000058400000508000012101000000060000000000000008000000100000002000000040000000800000000000000000000008000908000000000000000000004840000800800000000300000002000000040005080000000010001420000000000000000180000002000000000000000c000000000000000
  | 8, 10 => 0x600000008000908080000001000000040000000400000008000000300000000000000000007080800000000001420200000000000000080000000002182020000000c000108000000001000000060000000000000008000000100000000000000000009080000000030000000200000008000000080000000
  | 8, 11 => 0x20000000800070800010c101000000000000000000000018000000300000000000000040000000800000030000c2000000000c0005080800000030000000400000008000000080000002000242000000000c0005080000000000000000200000008000000000000000000000020000000000000008000a100
  | 8, 12 => 0x42020000000c00000010001610000000004000000000000000800021010000000000000008000000080012101000000020041440000000000000000100000000000000040000000800000010000000600000004008008000000000000000000000000c0000000000000020000000600000008000000080000001
  | 8, 13 => 0x60000000c00030808000000000000002000000000007080800000010002420000000000000000080000003000042000000000c00030808000210100000000000000000000001800000010000000400000004000508000012101000000060043040400000000000000300000000000000080000000800d4101
  | 8, 14 => 0x10001c20200430404000000080000003
  | 9, 0 => 0x400000008000000100000002000000040000000000000000000000200000000000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 107 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 107 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 951 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 951 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 729 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 729 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (7087596058701602995515913072752949111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95946__k11_aux

theorem PEqualNP.Outside.V_meta_95946__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087596058701602995515913072752949111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087596058701602995515913072752949111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95946__k11_aux.upper, PEqualNP.Outside.V_meta_95946__k11_aux.lower⟩
