import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129988__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x550f550f550f550f550f550f550f550f550f550f550f550f550f550f550f550f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa0a00f0fa0a00f0fa0a00f0fa0a00f0fa0a00f0fa0a00f0fa0a00f0fa0a00f0f
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x550055ff550055ff550055ff550055ff550055ff550055ff550055ff550055ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x5500550055ff55ff5500550055ff55ff5500550055ff55ff5500550055ff55ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaa00000000ffffaaaa00000000ffffaaaa00000000ffffaaaa00000000ffff
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf5a0550ff5a0550ff5a0550ff5a0550ff5a0550ff5a0550ff5a0550ff5a0550f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x55005500550f550f55005500550f550f55005500550f550f55005500550f550f
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xaaaa0000a0a00f0faaaa0000a0a00f0faaaa0000a0a00f0faaaa0000a0a00f0f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffaa5500550055ffffaa5500550055ffffaa5500550055ffffaa5500550055ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaa5500f5a0550fffaa5500f5a0550fffaa5500f5a0550fffaa5500f5a0550f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffee55ccf5ec55cfffee55ccf5ec55cfffee55ccf5ec55cfffee55ccf5ec55cf
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (9, 1), (4, 12), (9, 8), (13, 12)]
def r1sG : List Nat := [4, 5, 9, 4, 9, 13]
def r2sG : List Nat := [0, 1, 1, 12, 8, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f8960cc0d69373d6444ea8e743fc525303859c938
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcd111ccc22220c0f300c0c2200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1186673471d50d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2c9ff6534af4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f9e065f8a00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (5, 1), (17, 1), (5, 21), (17, 21), (20, 21)]
def r1sG : List Nat := [4, 16, 5, 17, 5, 17, 20]
def r2sG : List Nat := [0, 0, 1, 1, 21, 21, 21]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057c52c894e2bb78a3811d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880003380008330000c000c110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4699b0d166883
  | 4, 0, 0 => 0x8d3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e1529aaac3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe1c3803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_21 == dom_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_25 : Lower dom_25 roots_25 goal_25 5 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_41 : Lower dom_41 roots_41 goal_41 5 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_49 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_49 : Lower dom_49 roots_49 goal_49 5 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (5, 1), (9, 1), (17, 1), (4, 12), (5, 21), (9, 8), (13, 12), (13, 29), (16, 24), (17, 21), (20, 21), (20, 28), (25, 24), (25, 29)]
def r1sG : List Nat := [4, 16, 5, 9, 17, 4, 5, 9, 13, 13, 16, 17, 20, 20, 25, 25]
def r2sG : List Nat := [0, 0, 1, 1, 1, 12, 21, 8, 12, 29, 24, 21, 21, 28, 24, 29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 10
  | 5 => 33
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5e544dc9c96ef90762f7fb270ebc3db59d33f7a405587ae36cc3d5b32d7da9b205c1bd10a207d18
  | 5, 0 => 0xf29ee770e6e1bdbce2a23af8e2823e1de0008ae3d7564fbbd57c7185d2707281d038b5aecafe4652c5ba8a7ba755cab3a4e6fa879fa33eb092e8ea358e275d718c6034cc87d8698e7fd233f2672bf892618f55705b21cde154ad23c147875a4e40ebdf02350483ec30fed5382d9855e72d0e39b31fed798616993a810e722b900adb01b5
  | 6, 0 => 0xdc9a0b92d7564fbb95e373678c6034cc865805667f3a6b5974bc40264ea4f45b0a23838c
  | 7, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888a22022200000cccd1131113cccc00033003300c0c0c0c11101110
  | 0, 1 => 0x88888802223222300cc00cd11111110c0c0c0f3223322888888833223320
  | 0, 2 => 0xccc0ccc33332222cccc44441010101cc44cc440030003cccccc8b3333300
  | 0, 3 => 0x33333330888880833333030c4c4c4c40000303ccccc8c80110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1b16d41882e43ada541316541a82641882941a0274104c54188244188204
  | 5, 0, 0 => 0xc8c413a8c413e16e209caa01882641a841628c4762d6c311d6b51882c518827a28e620b14030b1a83104f25008eb2a0c41399623104eb01882f5
  | 5, 0, 1 => 0x1dc41628c2763546209faa398827500c416258613b546a11d6b61882c5e0c276af0620b1462d84ea019d6d400c4c5a0c413e9477504ea3104ec5
  | 5, 0, 2 => 0x1e188275
  | 6, 0, 0 => 0x184ed400c41620ee209d46209d8a0188274b0c413af06209d40311d683508275
  | 7, 0, 0 => 0x188274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcbdcc3cc03ed3c33fc12c38833653021
  | 0, 1 => 0xcb98cfde3c773423cc9acbdccbdccbdc
  | 0, 2 => 0xf3edffdefc330402f7ab0c12ffdeff9a
  | 0, 3 => 0xffffcb54ff7737670088ffff3423
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9a5c9a4001bf65bffe40e7a0bb6065a0
  | 0, 1 => 0x9a409a5f185f65a3449ffffc9a40ffe0
  | 0, 2 => 0xffe0fe5cffe34483e7a3001ffffcffe0
  | 0, 3 => 0xffe09a40ff60ffe3009fff7c0003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 27
  | 5 => 65
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7335a15df49431bdc9a0b92d7564fbbccd42af2b508aab39fa33eb08658056683a5bf576a56627e577186d257383a045457fcd24ea4f45b4dc9dcd0471689d842b5c1603d72058939d198a439a591952f8f4cdc2d9855e72aa9a6bb29dc4465115257670aa06543089f4058
  | 5, 0 => 0xfc90250ff69793abec73bb34ec257993e8a74740dc9a0b92c64dffc3bc7b8f40bb2303d7b91fea03b5df4800b3bd1ea2a8ca62a29ea60d029aab6fa89a1812d99655067c95e3736794d457029013e094865805667f48ef0b7f3a6b597edeee2574bc4026742edb5c7184a9af6d5a5b5e6b7d44eb68219fae679d8ba767671f3d64e0fdab606589b85f5c56ca5f34c8dd5e30625c5082f0844ea4f45b4c33281d49c8cba143d60cad417734f63d092f1b3546dc0e33ca33e0306e8ea3300320372e4aa4b62d2deca0268e8ec024f9d45322dd56c4212d605f1adb618f15b9b03a159ce3aa141b98c51042a2e80e367e880a23838c05ccc9c804bb68f70252079a
  | 5, 1 => 0xfd0c3dcb
  | 6, 0 => 0x9655067c6b7d44eb68219fae64e0fdab43d60cad2e4aa4b6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1020210206102000018510000000801010610102100021010a10140100000020a10006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5b0557691a68996806763543210
  | 5, 0 => 0x2b9d9299b999e77dbcb9299b2992bb52
  | 5, 1 => 0xb79b9bb5e5db9b909962952999b9bb19
  | 5, 2 => 0xb
  | 6, 0 => 0x9bb29b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 2 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 8 := S_29.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 0, 4)] (by decide +kernel) (by decide +kernel) low_41

theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 0, 4)] (by decide +kernel) (by decide +kernel) low_49

def isoMv_57 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_57 : Lower dom_57 roots_57 goal_57 8 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_61
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (32, 0), (5, 1), (9, 1), (17, 1), (33, 1), (4, 12), (5, 21), (9, 8), (13, 12), (13, 29), (16, 24), (17, 21), (17, 49), (20, 21), (20, 28), (25, 24), (25, 29), (25, 57), (32, 40), (33, 49), (36, 44), (37, 53), (41, 40), (41, 57), (45, 44), (45, 61), (48, 49), (48, 56), (52, 53), (52, 60)]
def r1sG : List Nat := [4, 16, 32, 5, 9, 17, 33, 4, 5, 9, 13, 13, 16, 17, 17, 20, 20, 25, 25, 25, 32, 33, 36, 37, 41, 41, 45, 45, 48, 48, 52, 52]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 1, 12, 21, 8, 12, 29, 24, 21, 49, 21, 28, 24, 29, 57, 40, 49, 44, 53, 40, 57, 44, 61, 49, 56, 53, 60]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 17
  | 4 => 303
  | 5 => 840
  | 6 => 447
  | 7 => 106
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xecb62c53d44fdb3fbfc39804bc406862b3597de39f584df988ddd1da851d44d8724f70f567c4e9225a642d0f576ff3d2510b93b530fc42ab1effb1651a9be6ed0765c122
  | 4, 0 => 0x36cb82b1359475c73553ec3834bb1a3433bf7d40334bbef4322885f43144c9133139c78c2fe2c3352ed8f6082deff6292d843e332d79b3892ce053cd2c5ad5dc2aba874e29b9268729548d0e28dae80828c80ad92723d58f26f9fa4c2302bc7222a8d9dd229dd3d71f717f761d35e6451bb402d81abb82c11a7b86de186c41d1183f1060183eb931182530e0177f542f1745f7bb170f03bb16628bda15028a9f14e8f09412ad3a7a0f6192820f433ccd0ee3a6810d47ae310ce550c00c6a1f7d099fa27a095746950942af150932519e08285f1707dd1610076f02b40764e8140729776f06785e920481fd9f043de07604123d970304df2c0250fec701bac80b
  | 4, 1 => 0x6b1711226a8c030d69dc3848693f451567cff45466dcdbaa66408f8d652302fa6403fb2462711e5f6221332e6187d37261360d7a600e84c65f87224b5e1d1dd65da01b7f5b99e8985a245254596ade7557ec3e9b54fc535f54cb399c54bc28b854144a1a53c4e1815372e8df536bff13534b3fd652d3cca1518aa52f5069817f4f7a00fc4d89d38f4b6ec7494ac5ec7849d8714c4995a5b1497973dd48cf734c48b030ec4791a13c473ff44e465e3ae646569057459e499742da25f2422f90b5419630f9418f9fa840faaf58407795584036ee7a3db4f9083d92b1ff3c1ea5863b8545ca3b7b85a63a7f458c3a333c403a2a3ca939dcab95396f53ae39177a38
  | 4, 2 => 0xa824b32ba73576bfa671ce57a4a992dea4815d29a2bba4fba14e41209f4c73f19ef5e7b79dbcb5479dbb73d09c49cc109c3013679c1077939a99c6549a3f723299bc3caf99762b1698936e91987acddd9514f74c94b19fc2940fbcb592496fef91cdc71090eac79b9033e1438ded01dc8bfa6f328bde86c08b9251e48b87d9048b5201ec8b362e03891930fc887a45b1873b1e8e86e8d78585d633a085790e29830531b1820e6a4281bcd531805b3b367f4276e87e6dabcf7e30790b7c085fc87b81e9e67af9b5fe7a9cd3a07a834b3a76e4d0d77523ab04747915c773d924ba71a24ec370f6b62c6eb94cad6e39b3d96d47af936d42c40f6b42d9486b22af41
  | 4, 3 => 0xdbde3675db21bbaadad4390cd9e93fb0d8e48478d8c786c7d8bff15fd840e630d7350372d5deda05d52695f4d39e28bdd193bc7cd065c8c9d03e6baed00ce410cf687f9ecefe6435ced131acce057056cdc4fafacb6337a4cacdb2b2c834c276c81b4e00c7cb20fdc75ae2a6c6e4a006c64b404ac610dd27c5fba81dc26f3ffec24f6986c238904dc232f756c182a582c0f94092bff4bbe9bf411d48bcc5d422bc55864fbb81df29bb7b4dd8bb24b33bbae1ee1cba595dadb8748c91b6382298b5a178a5b53bd933b415ead9b3b71dc0b3712119b1d907afb1c4926fb1930f93afcd7857ae15ef2dacfcfcc1acccd04cabb3a740a96f3975a8a15c62a82b447c
  | 4, 4 => 0xff753470ff74a4dfff34c31dfcbe1d46fc111889fb786f97fa93cf22fa8d6797fa8d5fa1f976dffef92e2518f92842faf7e92326f74c8f3ef70b07fcf5b8184bf577cd6df55f40bef4d33d44f47c7c68f473fe79f46ef96af40f2675f3d599aef38d0374f2eca0c0f2e84929f1f7d360f1cd2a90f082fc69ef80d116ef7041acef5396e5ee02ad89edac1ba0ebd31eedeae0fa3ce89bc1a0e4dc22a9e46b2d55e2215013e216fd69e187db4ce1185ebde0fc8db9dec1f440dc37137c
  | 5, 0 => 0x1711ab0d16b045871697630416628bda15e836e315850edc154aa50c14a9d39d1472cd5e12fc53ce12e83ba111b446ea1135ddcc10ef61b110da40a7106c3e150f8e12d60f82be4c0f1b60d40ee3c4e70ebed4fc0eb9d3130ea9bb360e879fdf0e76f8af0e2c93250df48f930da3e7380c4ca0460c48a63e0baff72f0b5fd2d20b21c7660af289a60ab53d9509dd98b5093b5dd908601fff080d1a2707f233cf0781291a0764e814075331b806f39be006ee16390574b4b804e81e8404b1573a0451c8ca0413243403a7b650037eebdd035a9b220251fd510250fec70191d7a2015ed70f015338f0011fcde70119d4bb010f3a540086b3af006af9b50016586f
  | 5, 1 => 0x2be348952b35c79c2b350b6b2aedc7902a790bc62a3c17522a1ef28629a0abe42960b07f2940552d28dc579f28c80ad927c523f3279c8fa02744d90d266417312618b90125db794d25d6d03b2542199124a376772452f49f2420087124064ec3230d715d22fa30b42205c1d121f6bcbf218e29ba21858b87215e451d20f2ded42096282d208475be20416bc22001ab971f6b27ec1eb66d7f1e0e56ef1de0314d1d75a7e01d255f061d07d7c81d0216231cef5fda1cc6ac701c8caff71c7b3a751c56001e1c17feb91c0a811e1bb402d81b10abb91ac68aa81a2318dc1a0d29071941597f193c9f44186526a31859a5f2184a921017ee203317de70be1743c7a0
  | 5, 2 => 0x41326b9e411ca5f940c07dc140b5adee40990be2401564663fab61433eb9b4313e845dee3e676c4a3e159fa93dca16f53d719e8d3cbc78ec3c73ed883c00344b3be565393ae95c183a996dbf3a842afa398a218f38b30d1b384962f4382644a23804dc29376c2d1a36fadc4c3602f538359f2c1735889bbf3555bc2e353a4af43538b24535017da134b4dfca3471d0dc339d838f336952f93358bf663307a03932f7172e32cd9d5632b47ec732569305322b850c31fc147c30cf1140306bc8f7305a383e30269f5d2f7e77342f62ae282ed8f6082e9993b82e36a9dc2deff6292d79b3892d73d6b92d12e3772ce053cd2ca480942c90bba02c1a99dd2c0b9bea
  | 5, 3 => 0x529db6ed5294edaf5291ae1d51be06f7518174b650a3868c509accb65037863b5020c9b14fb79b124f9c6d424f945ced4f34ce7d4eca98814ebad9d74e9b6ec14e4fe45a4e2020264daafa784d942c154d3035634cf7eed74cdbd4ff4cb0b5144c3ae81d4bdda0734afcc4404af8d3bd4ac178af4a5212a749cc5743495b301f494acd6b49473f80491aa41648cf734c48be5bcf4882ff85483988904809b7914791a13c4774d30b477038c3473e86074719882846eb190d46a8ad2f464ad2294614888e4606993045a75cc9454d8efb45382e44452e635e44083cf243bbd4c2432f535842d511e1428f4aa3423bb22541efcf0e41d797e841694c8f4164e5e6
  | 5, 4 => 0x6478412164750a1e642ed915642a4a8e640622ff63e3c0d5639579596389c0266360b47762f307ef62b3cff0629d90e4622966616227366c61af5225619f5f7261227b1a610f77e360326fac60214ad060074fc15fc6cae55f5acee55ee5f0be5ec439af5ebaf1f25e7e36a95e6a80f75e5775ce5dced38a5da01b7f5d66e4fb5d1b66405d1019ce5cc4bf895c4d04f55c12d3815b9d6c9f5b2525965acf0c9b5aafa5a25a3544e35a16943359e614b2589e8310581082da57a5ee6d579bf60f574e4ae3573568605685ee055630e3b75626c57f55eab2ee55e8aa68556c465f5512b96354d0042f541f858553eec964538640fd535569a85301fbf052b8e485
  | 5, 5 => 0x784c30ea7804005e77b381db77a43cac777f153e76d912a9761f0403760a6a9d75d8505075b07457750c0c3274f6115674f483c174eaaa5f74d9822974c591d5744ea624742da3bb73f3f61172effffd728574a372733b4a7207081471c11ba4710642a27102d99d70cd6ec670bea8f870a3e53e706bd6e67040d26f6fa0fcb96f57175b6f20ac466edeb73a6ecd03ab6ea73f136e7d0dfe6e69a0266e06404f6cdf999d6c7dcedb6c1972d16ba646096b1711226b17035e6a7bea656a4093d969efaea56951da6369469f44692d8aa468d13419689b48cd68269edc67bb522267b4e16a678d3f206786adcf670d510a66bb55ee659229ba655d1ecf64a9c08e
  | 5, 6 => 0x8928c88e89070f04886daf488862a6df884cac0387b78d8487843e6887352428872099e286e8d78586bf2437860c987485d633a085bcf8e485a9fd9585284cac84a4d3138454567a843ed557840d07c783809021837ac5f0835b74b4831dda2882945e8d8221cd3181fb445581dde1ff819ad311819a8af1817b1204815509668153434580c79b2f80409af5803c9bf2802019637f66a7667f0e56387ecc5f547ec65c617e7dae9c7e74f67c7dd285127da6be907ca875107b63aa177b5fac117b11eccf7b0b7c177afae8847ac2e7837a72cd087a6188c87a61578679be581d79bd4829797e50057979f1cf79349e1f792adf5478d9c93c78b3b97c785e0da0
  | 5, 7 => 0xa0bf502ca07a5961a010fae1a007c9cf9f6e796c9e6486e59e193dde9defcb1b9d3c15ce9cf3aa1d9cc56f779c2a2a099b8f75069b8d857d9b3625f39a8bbed59a7a08449a3fe00b99cd2e0999bbcb2499b349d7998c2ab198a602fd97d98de6975284159673cfa09641119f95c453e695c3a339959d1a67956e098b952d94aa94bc68e894b238d89409af939328d7909291d030928d4be091d81b1291a453f791a432e9916db83c9133279291104dfa90fd593d90e782a090d6449f90ae4da78fe90f658fd3466f8e36e2e98e31a3238dd9ec908d0268098c671a4c8bc107898bad60238b9b4a258b2439aa8ab8a4368a7c5fe18a47ed3d89e57b2189c92b42
  | 5, 8 => 0xb191d7c3b157db4ab1568c32b1495d3bb0e2025fb0378ee3b01c0a24af5a809aaf45446faed8545aaed7156baea8699fae9dcefeae7b382eae5d7f0cae09e68eadf5647eadc41f50ad802c90ad4b2b89ad48a871ad0c6c95acc1c879ac83d11aac67404bac407e19ac17333cac03901fabf25e7cabefcb1dab7dd380ab21507aaa446875aa28e773aa218992aa10ba77a96f3975a93df8b1a933d4bba9047b20a8e96248a8dda52ba8d08a68a8c4a438a8aa61e0a82b447ca824b32ba7c77f21a73f9668a539850fa4bef63ca4774d18a427c582a383d5ffa34fc7b4a321788ea31b9ce3a2ed5b90a1c37842a1c0d8b3a1bd9f84a1883dd0a1763c3da10775f8
  | 5, 9 => 0xc780f0e1c6c6e2b8c58535c9c4f9dc18c4e3a9c0c48f74e2c4794c73c44a1928c42c1df7c41351dec3b3c36ec386da38c296fdaac2687573c238904dc1bac2b2c1b2f96bc18b04b5c188c9f4c160813bc156a5f0c0d94d29c0d6c73dc0c7217fbf4bed1bbf239e11bf0432a7be310992bdea5c38bdc63471bda782f2bd675524bd5ffd5dbd18c027bc811f37bc67baf3bc506f21bc0dfe65bac9319aba69a32aba279dc1b9a93132b9a3c781b91a072eb8e55c6fb8c79fb8b7c55c07b7771805b6d6abd4b6568cd9b63198edb506f9f1b4dde39fb47c142db454f03bb3e4bc14b38e0559b2bb2befb2af86a1b2a50d70b2862104b24e5cd5b2487030b23cf15d
  | 5, 10 => 0xdbda7165dbc0df51db8b24d9db71575fdacfd263d9c2153bd9b094f0d9851380d96f19bdd93b14fcd8adce06d7bba096d619fd4ad5c4867ed5920a44d549204dd4ad409dd487f990d4345351d3e2216fd3c18bb6d364e5afd35b7389d34f8941d2b62985d25acd54d2514ee1d24225b7d1c16d98d187a43fd18587fcd17d1e94d0ee4483d0714bcbd018d363cfd7b9e4cfad6275cf57f48fcf53a206cf2ef5e6cebe94d3ceac390bce7c457ace73641dce2f411acd27ed53cd07aa7fccdb53b4cc6d6463cba9b7fbcb99760fcb6700f9cb3c246ecabf5e11caa56d21ca8f34bcca1ac56bc93cfc2fc8e963b1c8a5f482c8a39c73c844ee7bc7ebe9b8c7cb20fd
  | 5, 11 => 0xecb769eeec611f5aec424e71ebf2b644eb50c8eeeadbd9f4eaa326a2ea4ae1d1ea432ae5ea3771b2ea31b563ea01094fe9c12636e99e11f6e98767a4e986bd9ce9297210e82a057de7ac04e5e72d2fcde6d1af75e6b52ce6e6a5a94de61ba191e605a9d4e5d78a6be5c472ebe58b7c92e57ab3a5e553c058e47bda36e46aedc1e4471a65e42c4209e3cee986e3a291c2e392e24de3246b9ee2ef3e86e2e7503de2dc9d55e2853540e2617d9ee239abf3e1aaef17e1185ebde097db57e0136388dfdd0eb5df91ae7cdeba4660deacba2ade15f8beddda8a98ddcdc90add898722dd7c9902dd6ab1badcf5f051dcdd7cc4dc9a3fd5dc3b679adc37ae4adc35fde4
  | 5, 12 => 0xfe725f70fda17c7efd667420fd5513d3fd192916fce5bbcafccd1464fc800cbdfc3f236ffc322deafbe75daefbd5e82cfbb80fd7fb868141fb754722fb5f2ac8fb32e8c3fb17b8edfa5d550dfa47368efa284a22f999c383f904d2f8f860a4acf7d56d74f7b0eacff6fbd055f6cb4006f65cd6f0f637dee6f5c8d093f5a5e826f4ae95b3f4643b43f4502f89f43be3b1f42b46e2f41a921ff3977b8cf38d4b29f2e5a22df2490332f21767e1f2094160f18feadcf159a876f110e3fdf04c6214f0107a8ef002e110efa70643eee1bf86eedc17c3eeb14005ee9662b5ee3af0acee0edd2bedfbae95edb5ad65ed51f0cded2de3abed12b6acecdbae2deccb25db
  | 5, 13 => 0xffe70d85ffa7de8bff7b6ce3ff775f0aff0bbf2cfecc0a4ffec6e22efe820ee5
  | 6, 0 => 0x2622cdbb260f6e3d255c726e24d7d6ad2395a6c322fcce7621d771f3215e451d2066b318203e44b5203d46dc2021a2ef1fce04091d9214da1be625631b78be3e1ae0fae11a2318dc195a01f6193a20f31840930c181a09cd17de70be17b739d2179131341709766e167cc2c3152de9cd139171dc1318e49d12f8c2cd1284dea011bd3468114e80411147a3e510d2e81b10aef4d6109d7f54103a390c1028c38a0ffa7feb0ff96ff70f70c5ed0f6707220eefe14a0e9a356e0dbab21c0c14781e0b68f9620a301ddf0998c52d08f8cf0e085d682b07fd437206e00d0c067cfa3d05933f2904e366e104a5c7f4031bc16b02c7d3eb02b9f6a9015338f000bab9b9
  | 6, 1 => 0x48c248d2488497fe48377b22479403184748d111465831f245816c3d44d9f6cc44460e5c43bc545e432f535842fdf04742535b0a41b9fb4e4161289b40982eb7405db160404ce2453fab61433f6ffc893f40a2ee3f00cc063ee689ae3e676c4a3e48f29c3c3dc2403bde33d03a63ed5037a62993376f6afb36fb77fa36a52165364d22af35f0a4d335c4096934b0e13a342bf2e934199e1633c2ed7b33bd00d633783d9c3301974532bdede12fd20fb22f7e77342f38aff62ee22acb2e883b5b2e80fd3b2e57ab0c2ddbd0f12d254d062bb7b1e82baa31592af890b62aa865612a87986028c3425127e07bc5278f4c16274c75c82716dc0e2706487b263386e2
  | 6, 2 => 0x6df7c8646dd5b0006d6be1326d2b971d6c506a9a6bce32126bb7bb8b6b466abd6b35b6dc69fdb38469979b5768a1c07367c3cc0d67b4e16a67a44dd76746103e672a6c5167000d3866ad7399661f1ab065a0d2af65941c5d65172268650772f364fabca162a98c3160fecdf460dc4a1160cb5c8a5e91a9b35e8116495e6a80f75e6a53665dd1a4575d2768c45bca5a425b65e0915aafa5a25a68df035a225eac59efeb3c58229333579ca9095712ef0b5703494d5635761554d0042f546d316053a37cf2531d401652687b0751e5dc715170ed7750d83e6850cc853550c6c8e650a5caf8503325794e58b7784d939dc74cb0b5144b8f56114b1a0b6d4a911809
  | 6, 3 => 0x95cc862d956e098b9508321d94e5a80993dda44c92f62bc192bc348b9223857c92120ffa916f10919153e0bb90d12ad5906471f09037a200902e63b98f40fac68e9ccc7a8e31a3238d5ca8d38c98febe8aa06311881066cd87cc12aa86e9455e868889e2865caf2a8551dd0c84d28a83844b04f9838e189b836a0b79834ede7a8306684882484c85822ede128158c2498087099f7f6599de7e662d4b7e21de477da6be907d0dd7437c41d1a27bc7a4607bbbc7347b6354867a6869d77a0b115479deb99079cf0a1b77d8edea7623265975b07457754ee696750c0c3274f66e2e74e8e1f87460f2d77332181f6ffe3d096fab418b6f5d707b6ee9f5d46e874752
  | 6, 4 => 0xbc0159e2bb7e415fbaaa452eb841e99fb7c1b355b79a6cebb6d24ffbb6c09d8cb67d9390b6297070b5e66182b5e01d8cb46ba7d4b41c591bb36186d4b2f97630b2c8d7c5b2b76243b246a8ecb15f7bbab12f7194b0d2bb94b04dc0a7afab3a82af6486cfae95cdc0ae2a4801ae1a988cae09e68eae054c46ad802c90aca99c11ab86ccdaa9112046a6a865e3a6529685a62564c7a46ec15aa430b761a3a5ddd7a3787f6ba0b9f5aaa019c0839f7785a79e99efac9e4941f59e3b3d169e01409d9d8f59869d3e3f779d2fc3ae9ca590689c03e5ed9b81b9ad9b5b99619b06e45f9a8df0989a31ea0f9a26097899e3de1e98c0988f988e251f986c7f5195e75e04
  | 6, 5 => 0xddcdc90adc42c0fedb8b24d9db5aa558dadab8e2d9fef523d9851380d91139afd90a84add8c2db89d89c1b97d877d9f3d7a5745dd79b5625d758cdc7d7406b62d7019efad6e0d705d66a8b89d4063ec3d3b88631d31fd722d2f8a0bad2e94857d2b01556d1ac16e1d148362ad110fde8d0d5a75cd0c052c8d0494f33ce626c70ce11ed15cd37041acbdb53e5cb91e3fccb7672c2caf10798cabf5e11cab46b06c9a57ac7c8fabfd1c8f0a695c6a7f0c5c5efe268c5ba9f02c42c1df7c3affe87c331a952c2e0a862c2cce36ec256c1abc247c3b8c21f7063c1839896c1713339c0b53394c05b1a54bff8ee94bf0432a7be52b24fbe310992bc17a11bbc12f809
  | 6, 6 => 0xff82c712ff0d5be7fe62c6aafdf10938fdc966eefc377829fb99469dfae5e85cfab131ecfa6b00e3f9d1a127f9c5e7f4f92f2fbdf7967f50f75ea2e8f74b9fb1f67e22e8f66e977af65d729ef602f2b3f526040df4ba5e77f4a6a8c5f3a30cc9f3977b8cf34c419cf300e757f0540abeee81f144ec24d236ebb5247feb0c2bfdeafcdc04eaa21b4aea0fd973e9297210e82fe694e6f09be1e6d4365fe6d1af75e61c83a4e5d89510e5a369bbe570f64be50a09ffe4d7968fe4be6d12e4679895e45c47f4e37ec982e323e2cbe317fccde2770febe1a70052e157fb06e134fb8be0cf5f8be0c03fc1e0087f11df56cbe4de8ff6e6de39502fddcf0d4b
  | 7, 0 => 0xa70f0fe9a67660daa664eb58a2d2d5c39ced4ee49aaeb199995301648cba4ab68b622bdb7f6599de7d0dd7437bdf91897b4631cd7aa3c06377e3282076fc678f747577fd6ed843656d7c933068652c87674d25b66711cf2a62cc8bac60f092d45c2c0a365a7f155357df1c2f57bfc064546d3160524a3802523d81b050e66cfc4d85af644c65983e4c1c455a4764730e470ee36245a0ae9d44460e5c4441741443bc545e42e5c3df3d75ea883c618c9534d6177a343d686b337a674532e1b8362efcc05d2baa3159270d52a32673c9ce1c7b75051b8e04da1794ea17119f7c540fa633c90e1515b80ce7aa080b8b0e6404c36f2003a809000367beeb0182928b
  | 7, 1 => 0xfdf10938fd3c3506fbdcfa7dfb534a36fb439ac1f71871dff6c3773cf4a6a8c5f05e867aee5ebb01ec719de3eb0c2bfde822043fe7ad1545e7146636e708ad03e702f0b4e66f4d47e250dab7d79d5069d2e57e1dd24ccf0ed21a5b9ecfcd481ecc003137caed0908c9f928a4c5ba9f02c0e48d2fc0c3c02ebeff6a1fbd5303dcbc5ef589b79a6cebb67a6c83b3ce3ca8af7648c1ae1a988ca9550c6ba8c1066ea7f95c36a78aa80f
  | 8, 0 => 0xe8865fd0e3c1d732dda09adcd3b21256cefa400aa323d1d68cff9f0a788d02856921a5eb6888f6dc390efd9130ead9672f8f2932
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccc0c0c0c222211112222111100cc00cc00cc00cf33300003030030344444444444444473003300330033008888888884848484000333300003333
  | 0, 1 => 0x88888888888c888f3330000333300008844884488448844000000003030303cc0000cccc0000cf300330030033003cccc0000c0c0000e222222222222222
  | 0, 2 => 0xcc88cc00c080c003300330033003200cccc4444cccc4043333333333323332cc00cc00c000c0022222233222222338888880088888802222222222202220
  | 0, 3 => 0xcccc0000c0c00003333333333333232cccc0000c8c800022222222202020204444440044444403300000033000000000000cc000000cf333333333323330
  | 0, 4 => 0x444444cc444444cf3331111333311114444000044440000011003300110033ccccccccccccc0c3333000031310000ccccccccc4c0c4c3333333333333330
  | 0, 5 => 0x88cc88cc88cc88cf333110033331100ccccccccc8c8c8c2222220020202000444444444444444f3331111333311104444444444404443322330033223300
  | 0, 6 => 0x80c080f333220033332200cc88cc88cc88cc8a222000022220000ccccccccccc0ccc3300330033003000ccccccccc4c4c0c0000000001030103
  | 0, 7 => 0xcccc8888cccc8882222000022200000cc00cc88cc00cc80000000000000303cc88cc88cc80cc8222222222222222088cc00cc88cc00cf333333331313130
  | 0, 8 => 0xcc88cc00cc80cc000002222000023234400440044004402233223320332033cccccc00cccccc0332233223020302000000000000c000f333222233332222
  | 0, 9 => 0xccccccccc4c4c4c5111111110101010cccccc88cccccc8b300220033002200cccccccc00000003030303030303030ccccccccc0c0c8c3333333332323232
  | 0, 10 => 0x440044004c004f32233223322332044444444444c444f3332222303020208800880088008803333000033330300cc44cc44cc44cc47322000033220000
  | 0, 11 => 0xcc44cc00cc44cc022222200222022000044004400440047333111131311111cc004400cc004403300330033003303cccc4444c0c04040000111100001111
  | 0, 12 => 0xcccccc00c0c0c003333333332303230000000000c0c000c000000002020303cccccc88cccccc83322000033200000ccccccccc0c0ccc3300330033023300
  | 0, 13 => 0x444400004c4c0c0c000330003033303888888cc808080c1111113311131133cc88cc88cc88c0800110011001100138888888888888080000223300002233
  | 0, 14 => 0x4444cccc4040cccc000113300001133888888888888888e2222233222322330000cccc0c00cccc000000001010101cc44cc44cc40cc43333333333333230
  | 0, 15 => 0xcc00cc00cc00cc04033003300330032cccc0000ccc00003300330032003200cc00cc00c400c40333322003230220000cc00cc00cc00c1111111111111010
  | 1, 0 => 0x440044004c0c4c0d111111111111110cccc0000cccc08000003333000030334444440044404402222000022230000000000000000000d100333311003333
  | 1, 1 => 0xcccc0088cccc008800033330000303000cc008800cc008b3113311311131110000880000008800000000002020202000000000c0c0003333333333333131
  | 1, 2 => 0xcc000000cc0003333222233332020cccccc00ccc0cc00033003300300030000000000c000c030303330303033300000000000000407300331133003311
  | 1, 3 => 0x88008800880088033003300320032cc88cc88c888c888000000001010303cccccc44cccccc473330000333300038888cccc8888c8ca222332222223322
  | 1, 4 => 0xccccccccccc4ccc6233222222332222cccccccc44444400000000003020302cccccccc44004400000002200000022000000cc00000ccc000000003030300
  | 1, 5 => 0xcc00cc00cc08cc0b3333300333330000000000008080003300330033013301cccccccc00008800011001101110111c4c4c0c0c4c4c0c0000000000010001
  | 1, 6 => 0xcccc8888c8c8888b333333332323030ccccccccccc0c0c0000222200002222cc888888cc8080833333333111100000000cc000000cc00011111100111111
  | 1, 7 => 0xcc44cc44c040c0433110000331100000000cccc0000c8ca222222223222322ccccccccc0ccc0c33333333333333320000000000000808022000000220000
  | 1, 8 => 0xccccccccc0c8c0c80000011000000110000444400004c4c000333300003330000000000c0c080b311111133111111cccc0000cccc080a222222223232222
  | 1, 9 => 0xcc880000cc88000000000020002cccc0000cccc0407333333333323232cc88cc00c888c00330033003303330088cc88cc88c888c8000003300030033
  | 1, 10 => 0xcccc8888ccc088811111111111113130000444404044447333333330303232cccccc88ccc8cc8b333333330303131cc888888cc888888000000000030303
  | 1, 11 => 0xcccccc00c8c8c800000222200002020cccccc88ccccc888022002200200020cc00cccccc00ccc0000000002000200ccccccccc0c4c0c6222222222222323
  | 1, 12 => 0x3333333300003300cccc00cccccc00c2222220022222000cccc0044cccc00473003322330033228888888888808083333333330303033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x70d0030e010530e0a033070b123070b1130e0a1030e0a0f30b080c304080530e0d0c3070b0330a080030902083070605304020330201003
  | 3, 0, 1 => 0x2060c3
  | 4, 0, 0 => 0x2d0e022c4070e022b4072a02294070e28274072625054070e11244232202034210e02034201f021141e1d021c40e021b0c4071a11194180e17084071608004071502034140e13104
  | 4, 0, 1 => 0x71a12194331303004380e021b4210e022940e0203374073635344070e020f4330e13294070e32104070208064310e080540e28110c40e021c304070e282f4072e02254201f08054
  | 4, 0, 2 => 0xe131041407020f004070e29054334208004070e022740740020640e130f414231f03054334013344073f023e4073d080041f08053c4073b08004210203004070e3b3a4070e39034
  | 4, 0, 3 => 0x70e1b0544b0b4a114490208004480e02014070e471140e39080c4070203464070212344070e3b4542304020840e02110c4070e28034070e44034070210004070e3510407431a124
  | 4, 0, 4 => 0xe35110c40e02550c44f15020341e5402344073510004000e0a0833553000c4070227004070e35274201f320840e020f1c40752020340e51450c40743500344f024e004074d4c344
  | 4, 0, 5 => 0x71508054235c0203407435b034070e104541f5a020844b0b4a1242359020340e28080c40234580c4072e020341e021c344070857004070e56034074d505340e02120c40211000c4
  | 4, 0, 6 => 0x70e022940e0203644076362084070e27454610e02034210e021c4480e281c44350080c40e60080c4070e5f454201f35084481c05004000702063201f023a4070e5e054070e0d5d4
  | 4, 0, 7 => 0x70e021b44b4a0d004431a030c407535d0045235080c4073b10004070e3b2f4072e021b407431a3a42e02080c466021c004660e351c40e56080c4020800654330e135540e1303414
  | 4, 0, 8 => 0xe0f050c4073405584072a020840e023a0c4070e56534070e12054071105004070e5505420671a0840702290040e4208414070e16034312602084070e115d4610203004070206584
  | 4, 0, 9 => 0x70e350d4330e0a0840e16080c4071205004070e086a4070e3b034070e025e41e1f02694070203684072e023440e021c294070e080d40e10050c407021b004070e10574380e02084
  | 4, 0, 10 => 0x2d0e021c40e02036f4070e355e4330e133a4480e161c40726021b4330e420340208006e40e02126d4070e2f574070e32114310e03054074016344201f02104070e026c4070e6b534
  | 4, 0, 11 => 0x70e025540750081940208730c407403b344070e166940e0201724210e024e4070e2f244070e714543602340c4701f020844f0e02294210208004000402083231f35534073b03004
  | 4, 0, 12 => 0x702347644b4a06054075145004070e027540e0208014330e1c454431a110c4070e035740e020f0c40e1c05724070e02744070e3a05407431a274070e021240402083c4070e35114
  | 4, 0, 13 => 0x74408004310e020340e02270c4070e283a400070e0d3070e03244201f02034070212004071a031940735110040702550041f0805794070e35554072602784070e47104070277034
  | 4, 0, 14 => 0x4f0e02784235c02084070e3b114071503054330e130f4074334454073b53004077a0e354070b08194070e560840e28030c40210000c40e35100c4070e114540305000c44f1502084
  | 4, 0, 15 => 0x70e323a40756080040e08240c4070e563a400070b083070e55454207d13084070e284541a08190c42602250c4140e7c1c45202030c4231f560844034050c4330e7b0341f02033c4
  | 4, 1, 0 => 0x1f02087940e535d0c407431a1b44b0b4a034312602034231f023a4070e7f0843313100040e0a08414070e53574070e0f054070e3b554070e023a42e02030c4070e087e407430b084
  | 4, 1, 1 => 0x21c00724070e0283407020f824140e42534070e270541f020881407023a004000e02013070e353a4074d1a1140702341b4130800414070e105d44f0e4e054070e53244070203804
  | 4, 1, 2 => 0xe0203874613508004070e028648502080c4073f023440208840c4380e020340e11050c4070e28104231f16084071005004072a020340e28530c448431a1c40e02290c4
  | 5, 0, 0 => 0x7360234414330e13085070208008b54b0e4a115d50e08050c8a507360e0211500071502034330e1f020354b024a065854b0e024a1b5260e02030c5330e0208895330e02100c588070e020350e2802080c51e480e021c5
  | 5, 0, 1 => 0x70e3b02105230726020354b4a1105005078f0e02085070e3534535074302088e5070e02088d5400e08050c5070e8c0208500210e02034070e51085d5072e02080354f070203005230e021c03500330e13034004002340c4
  | 5, 0, 2 => 0x230208000c51e070e026950e02080c415070e08690552302081c3450e021a030c5070e020891514070e355354f0e02080c5660e02081c5070e900208507590e02035330e081c055070e3b0800507430e3b0854b0e4a12055
  | 5, 0, 3 => 0xe02080c725231f02080354b0e4a080d500070e020f420070e0210507950e35085070e08535d54b024a1b005070e0305945070e0203935070e3b08105075c0e020354b4a340558518070e020854b35920800507260208585
  | 5, 0, 4 => 0x70e351c535070299080050702980800500073b08004330e7d130850e0232080c500070e02104070e03050c54b024a0368507361f0208514070e080550007431a1144b2e024a345070e0203975070e350203507960e08055
  | 5, 0, 5 => 0x7430211345070e0811055070e35535d5234f0e0203507540e080554b4a1205005070e0210005070e280853507430e02105070e0305005079a0e02085070e020829507021c53005070e02038a507430e03055070e0325055
  | 5, 0, 6 => 0x4f0e024e40702089f00507430834055070e35089f523070e35535070e08059e507670e02115070e3b08575480e021c725070e9d02035070e3550535070e02089c54b0e354a0d5079b0e0208507400e02035070e021c115
  | 5, 0, 7 => 0x70e5008055070e0208a15073502030054b26024a1b5070e02081b5000e35530c4070e08055d531070e0203507670e0805523070e02115070e027c03500070e0227470070e02085480e02030c50e02080ca051e070e08055
  | 5, 0, 8 => 0x48070e16085070e3b1a085070e5102085070e7d08055000e02110c433070e023a507431f0203500070e2803400070210004070e2802115330e130841500070e35104070e0208a250007030500407430e02275074d0e02035
  | 5, 0, 9 => 0x66070e021052d070e0208507400203005330e02030c5073f0e0208507260e0305533070e1005500070e085740e02030c8950e0208970c5070e2808055a50e024a085430e02110c5070e0208a45a3024a08005074d431a085
  | 5, 0, 10 => 0x70e0208a85070e28081c5a7070e02035070ea60805507081c050050702034e005070e2813085072e0e020350e0805000c5430e08050c500074034054230e021c535074035023454b0e4a2f245074d0208345070e2808115
  | 5, 0, 11 => 0x208000c93507431a081954f070e0805500201f020840e35080c93500480e1c0544b0e024a125480e35021c5070e3b020354b0e354a1154b2602a908500071a081944b504a08195070e020319500072602254070e5608695
  | 5, 0, 12 => 0x350208000c507020834195520e02080c5070e0208aa5070e02085e5070e080579520431f020850e027c080c5070e02086950751020800533073508005070e35510854b431a4a2752307080500500070e08244070e0805415
  | 5, 0, 13 => 0x20070e0203507ae020800507020345005000e28080c4070e02039450e02080cad548400e021c5070eac0208500072e020340e5102030c5000805000c4231f02085354802081c0054d0e02080c5ab024a08005070e3b08035
  | 5, 0, 14 => 0x484f0e02085074d50020852007431a085070eb302085b226024a035231f0208695070e0203b1514070e02085070e0208b054b024a347650208000c8a5074026020350eaf02080c54b514a45005074d4002345070e0805725
  | 5, 0, 15 => 0x230e081c055200702083454b1a4a031954b354a11005001f02083c40e0208450c5660e1f02085b5070e02035070e0208785480e027c1c5070e0203b45400208000c50736020800500660e021c4330e1f0805507360e35085
  | 5, 1, 0 => 0x231f02034004b0e4a0d4070208690054b0e4a03245b6070e02035070e02534e500070e535d40e0253030c5005202080c4070e0208115610702080053302081c00500070e3b104330e35081c54b024a1200507431a080c5
  | 5, 1, 1 => 0x7b70e0203507024c08005070e03059f54b0e4a11455231f020805523070e56085334f0e0208548070e021051e070e0208533400e13085070e02033c548070e03055070e02089e5070e021003507400e026950e0208190c5
  | 5, 1, 2 => 0x70e11054070e5f0203507020300b15070e510845514070208005070e35021150e0234030c507960208005070e1f355354b0ea90305500070e28534070e02085d54b0b4a08195070e0208b9500070e02294070e0805b85
  | 5, 1, 3 => 0x1e231f0208507430e1105507430203005200e02080c54f0e02034e533070e020f507430e3503507350853005070208343c507020300b45070e0208bd50e02bc080c5bb070e08055ba070e02085070203000c54b434a34455
  | 5, 1, 4 => 0x70e08058a54b0e029203507400e0211523070234035070e021208566070e02035070208110050e0208b10c507260e02035070e3508115070e02085550754020800533070e03055070e4202035070e020358507400e35535
  | 5, 1, 5 => 0x74d0e35535004b0b4a08420077d0208521070e02035070208345854b0e284a45507430e021b51e07020800507433508345070ebe02035074002340c50e0208250c500070e021b4b50e02080c50e0208b40c50e0203050c5
  | 5, 1, 6 => 0x23070208b45070e02038e5074d0e021150e0208100c5070e084e0554b430b4a0850e0803050c50702085d005b60e02080c507670208005140e02081c5b20e4a08055074d0e4c08514070e7c085070e0234455070ebf02035
  | 5, 1, 7 => 0x480e021c0051e540e0208548430e021c50e08059f0c5480e02088a5070e3b0853507431f0211507020800bd500070e28114070e02084154f070e020850e02080c3c50e02c0080c523070e023a5077a0e02085480e08050c5
  | 5, 1, 8 => 0x20800b10c50726020300533070210005230e02030c50743260203533070e3510507260203255070e5103055070e3528085c10e02080c5070e0208795074d0e0805507430e2811507630e020850702030058507350805005
  | 5, 1, 9 => 0x7950e02035070e3b08345070ec2020850e0208580c50e08050c895070e5602085430208000c51e0e02081c5073f0e02105070e0208815430e35080c5020800b40c5070e02087254b0292030051e070e1608507431f08055
  | 5, 1, 10 => 0x70e0211195330e02088a54b431a4a1b5230208340c523070e16085660e02080c5070e021c45507400234585260e02080c520330e1308588070e0208507400805005330e08050c5310e020803507430e03455070e0253255
  | 5, 1, 11 => 0x4b024a341b507020800415070e35084154f0702080050208000c3c50048021c004070203008e5070e0208c450e02080cc3500070e3b0344b0e4a53245070e8c0203500070e025e44b024a0380507433550085070e1d02035
  | 5, 1, 12 => 0xe0234530c507431a0803520331f0208548070e02035070e0208a054f0e02030c523072602085330e02101c5070e3b08055070e0208c65231f02320854b0e4a27055070e0208c55330e1308005070e08051954b4d1a4a115
  | 5, 1, 13 => 0x70e355300507023208005070e6b02085075c0e020854807431a085070e0210345070e3b62085070e3403055070e35530c5070e0208c8520070e02115070e02039f507020800725330e1308105070e02112c5c7070e08055
  | 5, 1, 14 => 0x4b1a4a111952302081c0050e02081c4152307023453500331308004070e0203895070e021219514070e021050eca02080c520070e08055070e02110c533431f02085330e1f350850e02030c72500070e02114070ec908055
  | 5, 1, 15 => 0x70e51454070e02083a5079b0e020350e1d02080c54b0e284a2754b264a250554b0e4a11245070e082505507080500195cc070e02085070e0805b45480e021a1c5071f0208195070e0203295070ecb0208507020800c45
  | 5, 2, 0 => 0x70e08053c5070e0810055070e1c0305500231f08054000735530044b0e284a2f5b6070e080554b2e024a255231f350208507cd0e020850e02081c725070e027b0351e071d0208548070203005234f0e0208533070e3b105
  | 5, 2, 1 => 0x7b70e08055070e020830507430e085d5070e0208cf500070e021240708059400507400234035070e02031b54b024a08065070e3542535070e0208ce500070211004070e03055d500070e3511400070e0255407020800935
  | 5, 2, 2 => 0x23070e0210533070e35035074d0e020854b36354a345070e0208d0523070e0305507430e021250e0834050c50e02030c935070e710203507430211005480e1d021c5480740023450e02089f0c507430e3511533070e02295
  | 5, 2, 3 => 0x70208008a507430805005070eaf020850e3502030c5a50e024a035070e28080c507080500b45a3024a0300500070234584070805000c5070e7d021054b0e4a39035070e02112754b1a4a1219533070203005070e5102035
  | 5, 2, 4 => 0x7d30e02085230708340550e02030c8a548070ed102507260e0805507ae0e0203507400208b45d2070e02085000e02100c4070e4208055070e0210555000e03050c4070e0805585480e021c035070ed10203507630e3b085
  | 5, 2, 5 => 0x4b40024a065070e020f415d4070e02085480208000c54f0e0208725a7070e02085400e02030c507360e020350702084e005020803000c507950e025e5070e02103e507400e9d02533074002345079d020800500070e3b534
  | 5, 2, 6 => 0x7150208035070e2817085070e0208d6507510203005070e08058e5070e0210415074d0208005070e35510354f070e03055330e021c0354b0e024a275070e0208195070e0208d5507ae020834507027c0800507020800cf5
  | 5, 2, 7 => 0x4b024a12345210e020803520070e32085c7070e02085070e02d808507d70e0208548070e02695330e13080354b0e284a035400208340c50736020834507400e160854b431a4a12507431f3508500310e02034070e0269035
  | 5, 2, 8 => 0x740260208533070e03455070e22020350e02080ca4514070e0203520070e02085230e02088a50702084500507960e02035330208000c50e5102080c5d9070e02085330e35080c5070e024c035230e08050c500070e56084
  | 5, 2, 9 => 0x70e35081950007431a0344b43504a035d4070208005070e024e455070253030054b4d4c4a3450e0203450c5070e3553035070e020378507950e08055a50e024a1b5330e1f021050ed102080c54b0e4a1b055484f0e02035
  | 5, 2, 10 => 0x70805008e520231f020850e02080cda5070e5a02085070e08058d507960208345070e0211035073b0208005070e353b0854b024a27005070e1d0805507540e020354b0e354a2750702080019500330e1310448070e35535
  | 5, 2, 11 => 0x4b4d504a535070e0805dc5070e02083c507db02080050e08050c41507400234535334f0e02035070e0208105070e28082451e070e020350743023403507431a0811548070e02115070e020f085078f0e08055360e02080c5
  | 5, 2, 12 => 0x330e3542085000e1308414070e5002035070e51034552007020800507dd0e020854b2e024a0350702089400520070e3508507431a081c5070e02035d520070e023a50e0208690c50e1f020841507670e0203507400e3b085
  | 5, 2, 13 => 0x7df0e020850702030500507430208b45070e0305975070e35030550e024c080c533070e0211507020800de5480e021c5351e070208345000e021c724070e7d020354b435b4a03500070e023a40743671a08507c10e02085
  | 5, 2, 14 => 0x7260e02085070e0208275070e0208e15070e1f03055070e0208585070e08058954b0e4a0d5d5140e02080c50740024c34500070e10054e0070e02085070e28020354f0e02084e5231f02083c5070e350210507430e023a5
  | 5, 2, 15 => 0x61020800407021c03005070e35081050708030500500431a080c40e0203000c5070e0208575070ee202085430e02030c5020853000c50e0203250c54b0e5f4a455070213030050e3508530c5004b024a06407b70e35025
  | 5, 3, 0 => 0x48070e28085074054023454b0e4a27455070208003c5200e02081c548070805005074002340550e0208110c507e30e0208507400e02105070e0208c35070e2808035070e020876507400e0305507020810005480e021c345
  | 5, 3, 1 => 0x2307020300507350800b1533070e085d5070e0203415074002133451e0e02080c54f070e02035430208340c507150e02035070e026953514480e021c520670e020850708059f00518070e28085070e034e055070e025b035
  | 5, 3, 2 => 0x70e5108055070e022545507420208005000203000c4070208005850e5002080c5070e0208245074335080050e02085d0c5480e021c0551e0740023450740021c34507400834055070e0208e45b50e02081c533070e02555
  | 5, 3, 3 => 0xe3508050c507e2020800566070208005140e42020850e7d02080c533070e2808566070e350850726020800507e50e08055070e02037250743260208507260208255b60e02081c5330708050052d070e021154b2e024a1b5
  | 5, 3, 4 => 0x70e02320350e02081c3c54b4a535d005480e081c055020805000c5070ec202035330e13083450e0805970c5
  | 6, 0, 0 => 0x70e1f02085364b4d0e024a11600070e021c53500070208008e50000070e3b0844b024a085d0064b4d0e4c4a0864b0e024a344564b4d0e354a5364b024a08345864b430e024a1b64b43354a083460007950e020854b0ebe024a036004b0e024a1b500e6024a08005
  | 6, 0, 1 => 0x70e35020834607400e02085364b26024a03006070e0208030064b4326024a0364b26024a0325607430e0208036070e0208032564b0e514a030564b0e35284a0864b4d0e4a080564b430e284a1164b024a03005864b354a0805006070e0208030c6004b0e284a115
  | 6, 0, 2 => 0x4b0e024a111960000070e021044b40024a345860000070e030542033070e020864b404a080500600070e35020354b430e4a034564b0e024a5325614070e35020864b0ec2024a08623070e023208648070e020800600070e08340554807430e0208600070e02089f5
  | 6, 0, 3 => 0x7400e02080564b431a4a0803600070e02034e5070e3502081c600b20e024a03500480702080054b0e024a08c660007400e0203533070e02080060007020803005070e1f02080564b0e4a08051963307430e0208607400e024c0864b4335504a08600070e1f02035
  | 6, 0, 4 => 0x23070e0805507400e02081c6000e02080c93523070e350208607400e0213086004b0e024a1154b0e354a530060007400208345070e355002086070e3502085d64b0e4a34030560740540e020864b0e024a039f607260e020803633070e020810600070e081c055
  | 6, 0, 5 => 0x4b9b0e024a0360007ae0e0208500070e0203455070e021a080364b0e4a082505600000e08050c400480e02081c500070ed1020854b4a0805001964b0e4a0805b46000e3502080c5003307020800500070e51020850033070e350854b0e024a121961e07400e02086
  | 6, 0, 6 => 0x4b430e4a085d64b0e024a08cf6004b0e024a1254b40024a340364b0e024a031b6004b024a110054b0e4a03055d6004b0e354a115070e0208530c600400e02080c50007360e02085004b354a53005000e02080c8a548070e021a086004b0e514a4552307400e02086
  | 6, 0, 7 => 0x4b0e4a08055864b0ed1024a036070e0208340c64b434a080500648070e1d020864b4a080500b46004b024a345854b0e024a112764b0e51024a0364b4d0e024a08600070e02086954b430e024a1264b43024a110064b430e354a116070e02085300600330e02081c5
  | 6, 0, 8 => 0x4b024a0800cf6070e0208050c64b0e02a908036000007431a08400070e02030050007430e02035000702085300500070e02032554b360e024a03600070e350853500070e02030c548070e02080360014070e020850007960e020854b260e4a080564b40024a08b46
  | 6, 0, 9 => 0x70e02081c00607430e02081c63348070e02086070e021308006a30e024a08036001e070e0208533070e020803600074302083454b36024a0834607430e02081164b51024a030064b4d024a080064b0e35514a036070e02080500600070e02081154b0e024a08196
  | 6, 0, 10 => 0x4b0e354a0819600070e2802085004b431a4a0352307430e0208600070208050054b024a530300600070e080597500070e35080554b0e354a530364b4026024a0860743670e0208600000702030044b024a08450062023070e020864b0e024c4a03600070e02085d5
  | 6, 0, 11 => 0x4b431a4a08116000702081c005070e51020803607400e3502086000e0208000c54b8f0e4a0805600430e02080c5000007400234400070213080054b0e4a08058d64b0e024a1103600070e1f080554b024a08001960007260e020350033070e02105070e1f3502086
  | 6, 0, 12 => 0x4b0e4a03059764b0e354a03056074d0e3502086002307020800500070e020841500070e021a035004f070e020854b0e50024a0364b0e514a034560000480e021c44b0e024a035d64b40024a345364b0e284a0824623070e02083c64b43024a340360007400e08055
  | 6, 0, 13 => 0x330e1f02085070e021a081c64b4a080305006074d400e020864b0ee2024a0864b260e024a0864b0e024a0827648070e020853600070e02087254b0e024a085864b40024c4a3464b0e28024a03600000208000c4070e0208530364b024a03050064b43024a08b46
  | 6, 0, 14 => 0x4b43354a080060048070e020351448070e020864b404a08340564b354a0800b1648070e02083464b4a08059f00600230e02081c54b0e025b4a0360000330e13084070e0208340364b40024a340564be30e024a0864b0e284a080364b0e024a087664b400e4a03056
  | 6, 0, 15 => 0x70e0213080360000070e021144b0ec2024a03633070e02083464be2024a0800648070e02080564b26024a080064b4326024a0864b26024a082564b0e514a080564b0e024a254560000070e355344b024a0800586070e020803056000e021a080c54b0e024a08246
  | 6, 1, 0 => 0x4b0e514a085d6070e3502080064b2e024a0803607430e350208600a30e024a03500070e08050c51e48070e020860033070e02035004b36024a3451433070e02086070e3502080c64b024a08008b60007430e021154b360e024a116070e02081c03600070e0805945
  | 6, 1, 1 => 0x4b0e4a08535d600480e02080c54b26024a08586000e0208030c50743400e0208600070e9d020854b0e90024a08607400e02080c62348070e0208623070e02080364b8f0e024a0864b0e354a3453600070e08050054b0e024a088d600070e02088a50007430e08055
  | 6, 1, 2 => 0x4b430e4a030564b0e4a03250564b024a9808006070e35420208633070e7d02086074d430e020862333070e020860007431f020850000070e28084004b431a4a1154b0e024a039764b0e35024a03600070e5102035000007080500400074d0e020850007350208005
  | 6, 1, 3 => 0x70e02530354b0e354a089f607400e02085864b0e35504a5364b9b0e024a0864b400e024a0364b43024a113464b0e4a08110564b0e354a535d6000740020800500330e02080c5070e020834536000e02080c8954b0e284a085364b0e4a03050064f070e0208036
  | 6, 1, 4 => 0x33070e02084164b0e024a08a26004b4a03050054b430e024a2764b4d0e024a0364b0e504a0805607430e02081964b35024a030064b0e024a081b64b0e4a08055d600070e3b02085004b0e024a27548070e020872600070e02081954b024a089f0064b434a0834056
  | 6, 1, 5 => 0x2007430e02086004b404a340554b4035024a3464b4d024a083464b0e284a081164b40024a030060020070e02085070e0208340564b260e4a03056070e02081c5364b0e284a080564b4d431a4a08600070e02340354b0e51024a086004b0e284a0354b0e28024a116
  | 6, 1, 6 => 0x23070e0208696000e0208530c500070e0213035004b1a4a08195070e0208000c607430e02080c64b0e024a03196070e02081c346004b26024a25500b5070e0208523070e020853600070e0208b4500070e02030554b0e4aa608056070e0213083464b2e0e024a036
  | 6, 1, 7 => 0x4b2e024a0354b024a083419600070e02083c50048070e08055070e1f020803648070e350208600070e02081054b51024a0800600070e021c0350000231f0208400070e08030554b0e35514a086004b0e4a0824500b6070e020854b431a4a08196070e350208036
  | 6, 1, 8 => 0x7020800b454b4d50024a0864807400e0208600070208000c54b0e024a03b164b0e024a08b060007020800b150023070e020354b4026024a036000e0208340c507400e02080364b4d40024a3464b024a03450060007b70e0208500070e08059f5070e02081c056
  | 6, 1, 9 => 0x4b0e024a0811648070e027c08600230702083450066070e020850007260e020850033070e0805500000e02030c433070e350208600070e020858523070e02080564b0e024a03b4600074302080054b36024a080060007430e350854b360e354a086070e0208034e6
  | 6, 1, 10 => 0x4b0e5f024a03600070e02345354b024a0300b164b0e514a084564b0e35024a116070e020803456004b0e284a5354b0e024a085d64b0e4a0805b86004f070e020354b024c4a080064b0e4a03059f63307400e020861e23070e02086004b0e4a535d5000e0208050c5
  | 6, 1, 11 => 0x4b400e024a1164b0e024a120864b024a08110064b260e024a0364b0e354a0811600230e02080c54b0e024a035864b400e354a5364b430e4a110564b43024a030064b430e354a0364b354a08530064b024a0300b46070e021a080c6004b0e4a11055
  | 7, 0, 0 => 0x4b430e024a11600004b0e024a11500004b0e354a5354b0e024a0803057000033070e020854b0e024a08340374b4d400e024a0874b0e024a0853037000048070e020854b4d0e35024a0870000070e0208035004b0e021a4a036004b400e4a080564b0e51024a080374b400e35024a08700004b40024a345
  | 7, 0, 1 => 0x70e02034004b40024a080064b0e024a08345370000070e02083454b4d430e024a08700004b0e284a085004b0e51024a03600004b4a0805005004b4d0e024a086004b35024a080060000070e02085354b43400e024a087004b0e4a0805006004b430e4a080564b0e35024a080074b430e35024a087
  | 7, 0, 2 => 0x4b0e4a08059f6004b0e4a08030564b0e35024a080370000000e02080c4004b0e024a08b46004b0e024a03056000023070e020854b0e024a0834057004b0e024a340360000070e02081c50000070e02130854b430e024a08197004b0e024a081960000070e0208055004b0e024a530364b400e024a08587
  | 7, 0, 3 => 0x4b0e024a08030074b430e024a080374b0e024a0803257000007400e020850000070e1f02085000000070e080540000070e3502085004b0e024a345364b0e024a0803457004b260e024a086004b0e024a08586004b43024a08006004b430e354a086004b024a0800b46004b024a0800b164b400e024a08037
  | 7, 0, 4 => 0x4b0ed1024a086004b0e51024a086004b40024a083464b0e3550024a0874b0e35024a085d74b260e024a080374b400e024a08057004b400e024a036004b024a08030064b400e024c4a08700004b0e4a03055004b0e35024a036004b0e4a0834056004b0e024a089f64b0e35024a083474b400e024a08537
  | 7, 0, 5 => 0x4b0e024a0805007004b0e024a0811600004b431a4a085004b0e024a03006004b430e024a036004b024a0853006004b0e024a03256004b0e354a085360000000702080044b0e024a08530070000070e0208005000007430e02085004b360e024a0860000070e02080c5004b0e024a034564b0e021a4a08037
  | 7, 0, 6 => 0x4b260e024a036004b0e28024a086004b024a0805006004b0e4a0805976004b0e354a0805600004b024a030050000070e021a085004b0e024a085d6004b43024a083464b430e024a08117
  | 8, 0, 0 => 0x4b0e024a08056004b0e024a0354b0e024a083464b0e024a085360000070e020844b0e024a080364b0e021a4a086004b024a080054b0e024a080064b430e024a0864b400e024a086004b0e4a080554b0e35024a086
  | 9, 0, 0 => 0x4b0e024a085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff18dcd005e60a5f0f1f1eff0018210f05190870f0e0e100fa01d4a0ff00fdd
  | 0, 1 => 0xfae7f7af00ff022ff5f9e97000e723200fe01cd0f007c22f00180000fae6f78
  | 0, 2 => 0xf000c000f0e0e10f05ff0a7ffffeffd0f000c000ffe6ffd0f0e6e300fae0f58
  | 0, 3 => 0xf0018000fffffffff00fe0200fa00d48f0019002000e000000f001cdffffeffd
  | 0, 4 => 0xf0f191cff05ff0a7f0019002f0f191cffffffdeff0019002fff18dcdffffffff
  | 0, 5 => 0xfffffffff00ff022ffffeffd0f000c00f0519087f05ff0a7f05180850f0e6e30
  | 0, 6 => 0xe7232ff0ffe320fae6f78000e6020ffff8fdd0f0e0c00fff19dcf00007022
  | 0, 7 => 0xffafff7a000e00000fae0f58000002100fae0f580fae6f78f0fff1effff19dcf
  | 0, 8 => 0xf0e0e100fa00f5800000000fff1fdefff0ffe320fa00d4800007022ffafff7a
  | 0, 9 => 0xfff19dcff0518085ffafff7a0f0e0e10fff00044ccc18d89fff18fddffffeffd
  | 0, 10 => 0xf051f0a70fae6f78f051f0a7ffa18d480f0e0e10f00ff232ff5f9e97000e6020
  | 0, 11 => 0xff0f9e120f0e0e10f0519087f0519087000e00000f0e0e10f051808500500085
  | 0, 12 => 0xff018c00ffff8fdd000e7022000e6230ffafff7a000e0000fff18fdd0f0e6e30
  | 0, 13 => 0xf00ff2320f0e7e320ff00dcdf0f1f1ef0fae6d68f05190870fae6d680ff00fdd
  | 0, 14 => 0xfff18fdd00f001cd0fae6f780ffe7fff0ffe0fdd00001002ff5f8e95ffffffff
  | 0, 15 => 0xf0e0e10f0f1f1eff00f80000f0e0e100f000c00ff0f8e10f0f1f1eff0519087
  | 1, 0 => 0xe7232f0519087f00ff2320ff00dcdf0018000000e7022000000000ff00fdd
  | 1, 1 => 0xf0aff16a0ff00dcdf0a1f16aff519c870f000e10000e6230000e7022fffffdef
  | 1, 2 => 0xf001f022ffaffd6aff0f8e10f0f181cd000e0210cfc18f99000000000f5e0e95
  | 1, 3 => 0xa06168f0f1e1ed0fae6f7800001212ff5ffeb7f00ff0220ffe6ffd0fae6f78
  | 1, 4 => 0xffff9fdfffafff7afff19046000e6230fff0004400a0014800f003dd000e7232
  | 1, 5 => 0xf0e6e30ff0ffc22000e60200f0e1e12fff00e54f0519087fcc19d8b00001002
  | 1, 6 => 0xffafef78ffffededffff8dcd0fa00f580fae0d48fff190460f000e10f0519087
  | 1, 7 => 0xff518c85f00f90020ff00fdd0fae6f78fff1fdefffffffff0000021000006020
  | 1, 8 => 0xfff1eded00500085005002950ff00fdd000e7232f05f9087f00ff2320fae7f7a
  | 1, 9 => 0xfa00f5800006020f00ff022ffffeffd0f0e6c200f0e7e32ffffeffd00f071ef
  | 1, 10 => 0xffaf8f58f051929700501087fff18fddffafef78fff18dcd0fae6f7800007232
  | 1, 11 => 0xff0fee300fa00d48ffafff7a00a001480ffe0fdd000e0210fff19dcf0fae6f78
  | 1, 12 => 0xfff00e54f0fff1ef0f0e6c20f05ff0a70fae0f580fae0d48fff18dcd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffded805ffcef8750a0e17ffaadeb7fa5531687af5f1e805aaefb07055006ff
  | 0, 1 => 0x5aace97ffaaff9000a0c08070002127faa0f187faf5d0cfffaade97f5aace978
  | 0, 2 => 0xfffded80af5f1c80fffffd80fffffff8af5d0c805aace97f5aace9005aace900
  | 0, 3 => 0xfaade900fffffdf8faade9005aace900a5531680aa0f18000000007fffffff80
  | 0, 4 => 0xa55316ffffffff87a00310000000007ffffffd80faaff900ffffff80ffffff80
  | 0, 5 => 0x5aace97fffffff80fffded805aace900a55316ffffffff80a5531680ffffff80
  | 0, 6 => 0x7ffaaff900fffffff85aace900ffffff80af5f1c80fffffd800002127f
  | 0, 7 => 0xfaaff9005aace900af5f1e800000027fffffff805aace9005aace97fffffff80
  | 0, 8 => 0xffffff800000027fa55316805aace97fffffff80fffded800000007ffaaff978
  | 0, 9 => 0xffffff87a5510480fffffff8aa0f1800fff84000ccc5ad80fffded80fffdedf8
  | 0, 10 => 0x7fffffff80a55316fffaade9000a0c0800faaffb00af5f1e87faaff900
  | 0, 11 => 0xaf5f1e805aace90000000007ffffff87af5f1e80af5f1efffffded8005500687
  | 0, 12 => 0xfffded80fffded800002107f0000027fffffff80faaff900fffdef80af5f1e80
  | 0, 13 => 0xa003127f055216ff5aace900a55316fffffffd800000007f5aace9000000007f
  | 0, 14 => 0xa55106ff055006ff5aace97f5aace97f055216ff00021207af5f1e80fffffd80
  | 0, 15 => 0xaf5f1e8750a0e178faaff900af5d0c80af5f1e80faade90050a0e100a5531480
  | 1, 0 => 0xa55316ffa5531680faaff900055004ffa55316805aace9000000007fa55316ff
  | 1, 1 => 0xfaaff9780550048050a0e178af5f1e87000000000000007800021000ffffff87
  | 1, 2 => 0x50a0e100faaff900ffffff8050a0e10000021200cdd5af8000000207af5f1e87
  | 1, 3 => 0x50a0e17850a0e178fffdedf80002127fffffff87faaff97f5ffcedf85ffceff8
  | 1, 4 => 0xffffff875aace978fffb568000021278fffb5680000000780000027f00021200
  | 1, 5 => 0xaf5f1ef8fffffd8000000000af5f1e87fff8400000021207ecc7bd8000000007
  | 1, 6 => 0xfaade978fffded80fffffd8000000078faaff900fffb50000550068005500687
  | 1, 7 => 0xaf5d0c80aa0f1800055004f85aaefb78fffded80fffffff80000007850a0e100
  | 1, 8 => 0xfffdedf800000007055006ff0550068000021078af5f1e87faaff9785aaef978
  | 1, 9 => 0x55006f800000078faaffb07fffffdf8fffded80af5f1e805aace9780000007f
  | 1, 10 => 0xfaaff900a55316ff05521687fffdedf8fffffff8fffdef87faaff9780000027f
  | 1, 11 => 0xfffded8000000000fffffdf850a0e100af5f1e8000000000fffded875aaceb7f
  | 1, 12 => 0xfff84680faaff9005aace900faaff907af5f1ef85aace900fffdedff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 231 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 231 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 231 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 231 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 3 => 6
  | 4 => 211
  | 5 => 843
  | 6 => 706
  | 7 => 241
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xffc2a942fd0345ad8665a6998509a54b7c7b786149eac617
  | 4, 0 => 0x4d85af644cd078ab4c8abd1f4a0e1feb4632626043ad20f34268b72e414690d640b5adee3dca16f53da35bd73d6818bb3c73ed883a19267c393b6a9c37acb33e37aa424e362cfd2a34199e163281fa0731dd6c212f74eb102d5a3b8d2b52e53d2a3464022711a60f2682e47f266db8792634622f262deeb82618b90125e4cfef245b79602427a75523ebb45b2111a55920c72af22053c4021f41201d1ca1ce671bc4a5bf1bbb67371b45cd191aeabbbc1acef0b41a7f0a101a2318dc19aa4dbe1952096a193a20f318f181611832ead4134612cb0f9e50eb0e491e490d06e1da085d682b05fb6ebd0451c8ca039fa58402f7bff400f4c70d00adbbaa0069ffa5
  | 4, 1 => 0x9acb42049a661207992cce4d98162804956e098b9511e83d9162c36590d12ad58faf8b34892eeafd88e3935a88d978ba882dc0a2865caf2a84d3448383c5b79883c58f6d82647e108218963b81c505bc817beb2c80e9c51680d2bdc77fccb4797f93fbbe7ef2d5427d7329327bbbc73478ef132675d85050748538f57460f2d7743aa84473fbf9847235734c71d4d15670f561bc6d4bb3bf6b466abd6a2d52556a03866d683882ce6786c39f61227b1a60dc4a1160ad262d5e7ff2735e7e36a95c260df95a9e88dc55e8aa685512b96354bfe73c545f81a6538640fd52376c1651e5dc7151bf215351b2fc54518174b650e204824f47e9e54eca98814df5dc2f
  | 4, 2 => 0xe2617d9ee1776c5fe0f638f4e0651467e026ede5df91ae7cdae81922dae40864d960cf41d8c2db89d81fb63ed5c6182dd58f2afad31959a3d1afe04cd04a90add0063a59cefa400acce357efcc814b89cc728cb6cc231a46cbb572dacaee0483c90631e2c7675dbac6b4755cc699d52dc2bb217cc11ab5a5c0089bffbf4fbc6cbba7cce6baa990b9b91ed2f4b86bdb7db7771805b758cda5b5e8ae94b51eef55b3cbc4d8b3975826b38e0559b126ce71af8d332caf6486cfaf45446faeacb3e2ae054c46adf6f4eeadbcacb4ac9ebe15ab82523ea8c4a438a8307f64a81986b7a27ecc25a27694b4a1c854a8a0bf502c9f36a50a9db6ceb49d0eb5439bbbeb44
  | 4, 3 => 0xffef9273fb17a528f9e853b8f7eadef0f78b5080f72f5c4af39b1159f391dbc3efae447fecf12d7aecb769eeeb2a0dd0eafc4f82e6f09be1e6dfcfb0e5d78a6be58eead9e51b9dffe4bc0f8f
  | 5, 0 => 0x126dacce124b057b12204f8a1176e0c81114efab100c6dc20fee524c0fa633c90f886e040f4ae9760ed29c570e9e0b820dd83c8f0d8430d10cf6d4860ceb0abd0ce7aa080c906f6a0c14781e0bdf68af0b8c9a010b12ac260a568cdd09f356cb09d4bd9509a35417093c0e860930703f09177b880911b36208f8cf0e08ee4958085d682b08333e790810f92407b2486c0792a55f07409c7d0731898a07164c5b06ebe4d5069cdd5206526c5306453166063d10160615298905fb6ebd05536b8904b74e7b04a0a359040fed1003e9b409036c7f42034c37eb02efa2aa02c7d3eb02630141020cacf001a5166201980e4a0182928b01787af8011b656e00277270
  | 5, 1 => 0x20d26ae72086ee8b2069e281203e44b51ffe676e1f96cb9e1f6b12cb1f44e5a51f2b5f5a1f0c62131e52e5b01de70bc71de1ed171dc129821d7876931d30ca6f1cc9708b1cbb63041ca885e41c80f6c41c7b75051c3e9dcb1be8eb091b971c581b6b76d01b0d6fb51b02d4dd1b00bb571af620f01adc10011a895dcd1a7e990e1a2efacc1a0341e81a01df6619f377ff19beee1319b2c9e8199bcc1319957102196ecf48195ac8f0192d057818be0183188d4c931883c144180c146018012d8a17414cbd16b432cc161e6e981619bd1215ad55dc15844d5b156df0b01541c76514f118ff147b1109144b22e51370ea6b134f104712d7540b1284dea01283e4e7
  | 5, 2 => 0x36ec417036ea286b36a249a03696b929367f42f936135d9235f0a4d335c409693552cfcb3540557e34ac865333d2c33133bd00d6329b80523248c6d13211d00b3202d14332022096318905f8314a5154310769d230bddfb82fff20912fcffb412f5f72242f524a812ecf58eb2e5eba5b2e5756042ddbd0f12d984e602d1588c02d0890ee2cfa8e852c9529bb2c62f6292baa31592aac5eae2a3b3ee028edc185281afc2f27ceb9d3278f7fb2270d52a3266f7f4a26441084262cb5fe25ebb30225e4cfef25d4f8e425be722a2581eb602579e41a2576ea37255c726e24de3b2823be2e4f234aee2c2335695922aff91c229bd2cd21d19f2c2155eba621384077
  | 5, 3 => 0x491399a749095bea48fdb7de47e2ee49476aeb624764730e47139b8346f9ca1345c26f3945a0ae9d45816c3d44a3a83d446cce7f4441741443c558544372c9594336d27142fbed4e42dae5e342758ddc422b79f24216181c41ec500e41ad16eb417d2ca54136992e412ee6d74103582540cc3f6940991dcb40982eb7403bef91403696d73f92be143f00cc063ea21b4e3e2649683dd9add73d8e4e413d80eb533d75ea883d038ea23c4137723c1c77913bde33d03b61dacc3af6e6363ac966d43a9dfac43a8ca5713a7da4223a546fec3a0747a539cfcfc138eda39338baf3f338b2bc82383bc24038370a2437f66aab37a62993379cf09b3761603136fb77fa
  | 5, 4 => 0x587faa2a587956325874f2f1586670b5585ad69557df1c2f56b0fd015644c3cd5616c06456165ef255de9d2655a4d05855a17a175503b19854b4c5cb5497b348548d33db547c2b305457748253f484cc53b6b65d53887134535836a352a34b38524a380252059abe51f8b5fb51e050b051bf215351a1a681517c58e05176364c5170ed77515f563f515ec01c514ed0405114fefc5113b5da50c6c8e650b5708450af71514eb875794e58b7784df5dc2f4df495714d85af644d5be6624d5bd7454d1e48a14d100fba4d0e06b54c7f31ff4bb0b1824b8f56114b36601549f8e44d49f361ef49c9993549c419f949b97f2149aed60e49792c20495f8491491626ff
  | 5, 5 => 0x6be87f0c6bbd0b626baceea26acad16a6aa500936a5e17bb6a242e316984c68e696cf99f68652c87685a641e684d8f9b67d30ad467b8577c67a44dd76723948f67000d38669455426686b87b6642622765a983a965a0d2af655fa161653b7b07653667d8651722686462fc4c641d639363ae3c9963ab0095639dd8f263625fb363611865631f7fbd62cc8bac625f421461f19aa8604ad4f6602ed7066025560360189b075f99aa1d5f4259b05f0d35a25e7ff2735dac3ef05d56bca65d32da975c8c940e5c76ba125be2d5485bd1307a5bcd25055bc34beb5a7f15535a225eac5a10e92a59c39f23599693055963db115945bc1b592cf505591909e658f7494a
  | 5, 6 => 0x7f3f19b97f03ca937ddf2de77dbc6c0e7d5795a97d49464f7cec68f27c9188ef7bf85b207b46df3a7b3fd3e07af8375d7a89fdd87a56a7e57a3f6fa279fb56d879f93d9a79e2349a79e0995779c1a1c179a55d8e7988588578b85cf0786dbd15782e7a3d77fae363773260c27704d74677019b4276c11c4d766c28377617e890760559d475f0625675282b7873e780d873a16fa3738571b37345edd87312c79c72f584b472ecc2a472cd73487275712a723b576b71c0f2ba70fc0bff70919bff703d5252702332e96fe32ebb6fd578066f129e6e6e98f9c16e18be246df12e5c6d26159c6d25389f6c9c56c86c506a9a6c503a1b6c44f8856c023ffb6bf47c1f
  | 5, 7 => 0x965d02f596274c0395e75e04957087bc950bf07e94e17ef39470e47494607a6d9423b9d993e23d7491b2736c918044069153ccf69142445090aeb8c790abbee4909fe0fc9007a89b900731ed8ff47aa08f1877de8f0d20de8ed619208eb92a468dc7784e8d80d4988d3cbd368d183c6e8c0ef79d8bb4cb088b91c8028b19f4ac8a1936488a166efb89ce039189c3cb3f89af3e2e89210e6588a58143889ec35a880cd23487b5cb718711e1ce86e9455e869c888585aa4e8d8591f21885847db6846443b1844aba038416ae4483e6772383bfbb5e833d1c888306684882ed0b9e822510a281730282815b9e2b8138775080e22a898071a6dd8020e6687f740971
  | 5, 8 => 0xa7896075a77d7ffda749cae8a738d821a72e1f65a6d10314a65a292da655f73aa6529685a627d197a5a7ee25a5a1dfbaa58f72eaa5479a70a46ec15aa384fe66a33abc41a307f501a303b1aaa2ec4f57a2d64af5a2d2d5c3a2954894a263bb8ba231aa70a22cb3cda21efd18a1c854a8a19502bea15882b2a08138d89fd9e7d59f67116c9eac6a479e99efac9e3e01319e3b3d169dd054ff9d7310d49d6088709ced4ee49c32c0689c2fb3cd9bc1a7ac9b81b9ad9b3341139b02fac79aaeb1999a8df0989a6612079a04d73499e0d277998279ce9962b0d99959479e995301649933e7c298e9cabf98dfdc9d98c0988f97982f46972d34e596e9e37896a62773
  | 5, 9 => 0xbd291accbd0e2336bcfe7a3bbcae4d42bcabd3e7bc83a4edbc4da859bc20f7bdbc0159e2bb513c3bbadffb22ba97a12eba0417b6b9ed4a26b9296a1eb91ed2f4b8e9904db8e60d97b8cc7f99b8afd222b8623cb5b80b49cfb7ce02c8b7389a0fb6a89d3db632b418b5c44b02b54fcd62b52db8fab4e3aabbb4af1d5fb46ba7d4b34fc4e2b31db665b2b715d3b2451651b0dd1760b0b2b3f6afab3a82af7648c1af6486cfaf181308aef8ced9ae6f12a2ae44cc0badc41af8ad5b71e1acc775e3acb94b86ac9b7142ac7174c8abe6c43eabe5dfa1ab8b3c07aab2d18baa8ede53aa50e845a9da858ea9b3765aa9823a99a90f7aa3a88636b5a81dc985a808f7ff
  | 5, 10 => 0xd2b01556d2898fa2d24ccf0ed23b598cd232aa9dd1ac16e1d118f392d110fde8d107dd18d0d5a75cd00d361dcff52c5bcfcd481ecf90b590cf77926acf5b9150ce5065a5cd1fd3c4cd12a6c6cc8004cbcc6924f8cbd08e8acb61e47ccb4a6e4ccb0c620fcaedbcc6cac9356dca627b1eca32ec75c9d17745c86026eac7c24281c708a2e9c5efe268c5b112dec579a9cfc55d6961c4cd249dc396635bc321a791c30b4bc7c2ea9a55c2bb217cc2512dadc2329477c22f60c5c1e227d2c19e8e7ac18f0d0bc139a650c105ef31c0708bd0c04c6d7fc04a9288bff8ee94bff41abfbfc20888bf9e735fbee1d6b4bec75eebbeb6667abde57900bd4642ffbd3740bd
  | 5, 11 => 0xe6b1f4a1e5e02a4fe5b82813e591f439e546ca93e519b974e502b18ee4fa428ee4abc9b1e474416ae4679895e3d8c19de3c1d732e323e2cbe2d6b0b0e27e8624e250dab7e2366fefe1d79dbbe1a70052e120bdf0e10e5143e10da096e0913e65de98270ede8ff6e6de525fd0de39502fdddba300ddd7bafcddd4c119dc156a8ddc0d9ac4dbe56c54dba5e5dddaff5b05dadf9768da27c1d1d9db015bd9467d15d90a84add89c5884d89c1b97d842530bd79b5625d79842a6d782b8a4d72dbe01d6ea2577d6e869add6c6e5c3d6507705d5ce8378d5a7c85ad54d36bcd4a3c209d42ce971d41129a7d408e741d4063ec3d3df83a5d34ab56cd2e57e1dd2d3eb27
  | 5, 12 => 0xfc47db68fbd4b5a9f9d24e94f9b44583f9904280f83968eef75ea2e8f743cc4af73628c6f71871dff7172b6df6c3773cf69cbc1ef5a23461f5659d5ef545faa0f4e66c30f4bc1a41f4ba5e77f425fa38f328d76ff1e69193f1158d5ff0f608def0511ba3f01be97eefb1de91efae447fefa34219ef1fa91bef0c6694ee4fa627edf82058edf25f81ed5f7149ed5313f3ed21a2daececb206ecc53936eca42d7eec3f6210ec24d236ec199139ec0d8f89ebb5247feb5d1bd3eafc0f0aeaf1f0d2eaeedd53eac66b09eaa21b4aea7b8aa6ea73ee66ea0fd973e9e0cfa5e9b7aa9ee86fd493e8589265e82361f6e822043fe81627b6e7fb4921e783841ee706ba60
  | 5, 13 => 0xfffe71dcff95fcbdff8734c0ff717265ff702be6ff18b65ffe4ff1e1fdb742d2fdb51e9bfd15ed12fc725147
  | 6, 0 => 0xebee6a50eae78b40ea9e4e30e6aa20b0e4b342b0e3b84b60e2d19890d46a34a0d0d0cec0cfe2d5a0ce7aa080ce438740c6f88b80b80e7490b6453460b0a0d470ab9a6b10a76c45a0a1a11e90a105bd40a0a9cd009dd977109c1998109b28c12098162da09513799094eef6a092a5c170928ea72090b75d709099b1608ce1b9808777f3907fd1a8807ceabe2079e92ba073833cd0734909406b05283069cdd520625603705a6a92d055117fa0524f0f5052469dd0515ad5c04d5218f0454e5f203fc830603794e270356706f0256bb2f023a421f01fa9aa101e9167001c7544601c55325012ca4160120eae3011b2e940106f93800ec6a2800878b270010df54
  | 6, 1 => 0x1ee1a9111edbad001e82f8591e65f3501e60db9f1e48fa021e2585131e21e6bd1df1f33f1d4e7d191d01a1981cb2a8d11ca2f95c1bd3c36b1bce19e61ba8d07b1b9bbe8b1b9ad06b1b97d0421b3d08c71b028c6d1b00bb5719fbe32c197944561929336c19068ab6188a4ac31809471817bb5915175472e616de645816b2c5c616a25f601675c5e815f5385d15b0313f156b88161567d957155bd8a1155781e815538b3d14e144fd147a7c801447e541133fc01f12f33d6d1223496d12204f8a11830708114779611146f9051130afbf111676801108aabc10e8f32d1092cfb310793bdd10341efb101e5c680fc480530fbe106d0f47d8700f10bb460ed4e472
  | 6, 2 => 0x34218d2c340c7ccd33ad81e733ab0300337ede0f32f347723259e7b631b7764c30ead96730bf9a8630757cd33040ff02301cfa452fd654342f9ed8a72f956f6c2f8f29322eff6b282efd119b2efcc05d2ef6de092e3fde392dd851c72d75a4bc2d539d7f2cb60edd2c19f4872be0e5702bacaf8a2b892de62b5891d92a9ca23b2a948fab2a60e2bc2a5fe1a729dca44d2984e25028960ff82872242d27ee9b3a27ceb9d32754686626d6c04526c062692686f44d25ebf94e25d22b0925a34c44256c3388251240ee23a9095623938dbe2378e504228213ca2249cecd2237dd8921cdefd02056e73a20555e161ff5542b1fec7fa41f44e5a51f271df01f0c5099
  | 6, 3 => 0x4ab702124a30969649ff8d3249b97f21498becb04914fe3d48f33da1486cb13e47f8849f47ce016f4735526046eedbc4465be7e846311eac45c26f3945a0ae9d458ff3f244a7c9c04444ac3743ce009f43b9fafd439799af435ae61143039db142f57354427a7fd74222076f4209a14241f4aa524136992e4125908341053a2040cb062140c8798c402af7203f559bb83ee3e92a3ea21b4e3df835933c9650fb3c34e2e03befd8773bd7cf943b83c23e3b61dacc3a9dfac43a1af7bb3a053c98390efd91386dd23e3868db9b381cf2e23794aa8036a249a036794fc736583b6136160fa33599c8e634fd929234edaf9d34da4fad34d6177a347a28ff3479c87e
  | 6, 4 => 0x5cfe01bf5c2c0a365bdb0e235b8638085b521d675b31ab335b094c6b5abb0dbb59fdf302598cb82a595dcf5f5926c22358f7494a58b2244358add89e58989892588d557b588b83f1586ebc45586b889357dab64857a51019574216ff573df85157395e09570bb05d56b43e5355ddadd455a17a17559cc7065561144c552406c154a056785492f4d2548661925421a0ce541eedfb5406f6bc53b6b65d5373688b5289d027524a3802523d81b0518d640950c608945019b799500589294f8a1fd64f6591ec4f08a7674eee555a4e5c2b3e4e55a64b4e47719d4e0a97704d82e46d4d74c1dd4ce4c50b4b9eac244b7dc3dd4b4fb1214b3c55294aeb452d4ae8de08
  | 6, 5 => 0x6c0aab466be87f0c6be3f0286b146f5d6adfe9d76a69113f6921a5eb691012f5690b87f868f814c468eaae2268c5b7706888f6dc6877815a67651b55674d25b66711cf2a66b7c9bf6689feaa66887665663154296621603a65ac7140653f21ba653667d865356ba5652e4e756513c231650bbeb0650808fe65024caf648c8d73646ea94263cb619563ae3c9963ab0095639f93c06391a14e63404b2962bc2c996223e038620abc3061e2a017619e0c4a6186961a610858a461055d3b6068c254602ed7065fd4bc575fb8ec7d5f5d82335f3174415f0a77245ef0823e5e8ab9875e808d765e707b965e5e4c3c5e59b1f45e3f78b55dd4923e5dac3ef05d0e05ab
  | 6, 6 => 0x82e0554c827b89de81d02d5a81bd20d9815b9e2b812b0521810cde8d80306b9e7ff3d26c7fbf1c007fa853617ded2fcd7dbfabec7db40f0d7d49464f7cee1c6f7cce54eb7ca0d9757c8fd8bb7c1c521d7bce1c077b938ce87b82f2617b55e1427aeda7627aa3c0637a450fab7a136f347a09b91f79d6ee70798b65047961ee367912d87e78b85cf0788d028577f8431877e32820779e6682774a79117749c8647705a68274d44edc747577fd73f47046729535bd7236b8c971ec8f6770db7dda70c5e49d7085eca76f8f5a086f82a4e36f2daa406f23f42b6ed880526ed843656eae22d46dd46a746da9cda86d8e226c6d69e5cf6d281fbe6d264d456d24917b
  | 6, 7 => 0x9dc056f89db77a2e9c8e94219b2b09129a9306f59a272de59a26e8e29a25dbd799885fb99962b0d9992bca7898c7ae59988b0fee97b4a2c6971257e396639a3e95d4d69895d2248b95ad9a339543ec88948c19af9470e47493f36aa093f1466993e23d7493124cf0925d83d390d7eca190b686f1900e76629005c1388ed77b7e8e9c39338e756e3a8e3e1bc28d9baa588d7ea37a8d7250948cff9f0a8cd8e3ec8ba1c52c8b2293fe8af71f838adb12158a95c2de8a047f32893215f2892e11878918210c87e861bd876d61f2868d4371862bdf2185b574ea8594a31185028661847b425684423ff2842e874f83bbbd368379f8b28328d9d48313e72083016104
  | 6, 8 => 0xbe0ae1a1bdcba780bcad69a7bcaba718bc20f7bdbbfa99f8b9f24198b80b49cfb7f3d39fb7921374b7746845b7389a0fb718087ab67a6c83b5810d73b4233395b41e14e5b36cf23db3082dc8b3059859b2bd1e92b27ac599b1d34426b043e991af692d46aefa2951ae98a7faae2a9f83adf51653ad08ca34acade7ceac8305c0ac55e4e0abaa187eaba98fabab7def33aa59de4eaa50e845a8c1066ea8872d49a8004a4ea6d10314a6c87843a6be13d6a612a4b4a560512aa414645da3c0589fa3289336a323d1d6a294dd9da22b998da1c958ada1b569bda14ed3f4a0d88cf7a03fdde8a02f7e99a010e5639fcb6cfd9f7836549f2a71269f0e452a9dcecd2d
  | 6, 9 => 0xdbc90e6edb36beb0db2f1427daa185abd9db015bd9aef127d7e93eb9d7b95473d73f7ff3d7142b5ad6d54599d678423ed6380d21d520cc98d4fc3bfbd4ccc749d49b026ad3b21256d2e57e1dd2898fa2d2589f5fd23ba3b8d23b598cd226ab13d21a5b9ed1330e04d0da2292d0c8cd3fd0bae2c5cfcd481ecefa400ace5065a5ce329279cd9d87ffccd2e0f7ccbb6ac7cc003137cb3ebc95cae8ae21ca9c0cf5ca32ec75c9f928a4c9577eefc8d7a820c84df7d9c83ef911c83e4864c70ce5a4c65ac6adc60c230fc4b68616c49ae229c344b8bcc321a791c2d9e4c6c277e8cbc11c3896c0c5e280c0bef587c01da115bf762516bf5fbafebed580f8bea7cfa0
  | 6, 10 => 0xfd3c3506fbdcfa7dfb534a36fb36248cfaaeb54ffa9f241afa598b61fa160640f9d6ea03f98d7274f9754e13f69cbc1ef686fcc4f66afed4f5b37953f5a23461f4cd5b31f4bc1a41f3ea01d0f2b2e1e0f1ff73b9f14a08acf0abe195f05e867af04d10f8ef2fd5deeede6bf2ee96fe63ee5160f5edc4cac1ed319c08ec8fdcbaec3f6210ec199139ebdda1e5ebb167d1eb3fd966eaf95734ea939c50ea6e83dfe8d2220fe8865fd0e7fb4921e7b880aee7ad1545e75126cae706ba60e702f0b4e430bd3fe3c1d732e3980e30e363f178e35730bde1ecd950e13fa748e0135e64dff5a6efdfd48101df6a403cddc63f6edda09adcdd9942a3dd4fc351dca2c892
  | 6, 11 => 0xffc0ee5cfd5fbc5d
  | 7, 0 => 0x3a33bd14399ca66b399b0e0538d1056b3848117737c9d5d933054d3b3226d5213139f6ef312002092fa0b86e2f9ed8a72e496aee2e2278742ce410e52c9b71eb2c10fe662a3149d129989ac2289b38b228384c9b2329fa6322f5885f21232dd12100ebab20355bd41f9cacc51eb71bda1e4218c01e1e6ccb1d3015511c9766421a81b71a195f74301886e8891717584a16da2179124c7d47121598db104f97020f58b4be0ef334200d9783eb0bf45c850afefb050a8bed6d0a2114ba091b8bef086f3c19081de5f405cb81d60569d20e05304ddc04dd3954036b998202ee9daa029e9db00205d3ff01fcf09001eba076018aaa5000abb66f00a1405b0091c189
  | 7, 1 => 0x6921a5eb68c5b7706877cb866877815a6762bf3a6685bbcb653667d8648c8d73643375bc63a4a6ba61c1332d60d834c35f3e9b105ee01e1c5e11b6335de2eadb5d490d725d14cb615b9ff6d75a3787bf595dcf5f58bee1c658b947c558b410995758606457020a4e56955d3e53273b7151b16e514fee7b674ed059404ecd458b4e47719d4e2ffb6d4e0f42f04d74c1dd4c06e7864b29f2c94b03174749a76712499f19ae49445596472a00a446915195460e446945f44f834508b673444e756c441a2456441354f343fbf3be43e2c35c429514f942871327419231bb4149bbcb412fc6e54096061c3d0c9a153cfa3ba43b801f053b287f753b1a2ded3b0e8a8f
  | 7, 2 => 0xb1ba6d0fb1793095ac092051ab5134f3aaf972f6aaad701ca6e0c42ea323d1d6a0771928a05639b79fbd8aa89f6683e59e1bd5bf9e0ad3b09b942d679ad58d1b9ad404d699574d219852f4fe9775679496f744c996dcb8859696e22a94b450c5933610cb92bc0a07928b072690eadd1d90522e0e8e72be008d9537d68d170dcb8cd8e3ec8b84ec7a8ac5c83f8ab6b04b894788458852739a857113ac84156377831faa8c827b89de81357f02812c2c8f802e4f707f346c797ed29f3b7c198fe07b80e0d1794d838576ade4857610a8cf75a9f64d75a6680a71b9153070235e056e66862c6cb46a0c6c7434ef6c6881536b3863c96b07f9c36952295a69393e0e
  | 7, 3 => 0xff343c92fb7b4988f66afed4f467baa1f21735f1f1c25fd6f0f73589efc8dff8eea47380ebdda1e5ebd8eed4ea8783a3e8865fd0e6804f56e5249f21e18bd8efe185d94fe0f329e0e0a604e7dff5a6efdff51e1cdea8d90cd8c16ed4d8b6a7a5d74161eed704a15ad614e71ed57b8762d0da2292d089c182cff11273cd133ccac6b1a4a1c6a98a84c68eba89c610db75c1ca31ebbe0ae1a1bda7e030bd0f3121bcc31c1bbba8f595bb5360b3b5810d73b4a21b1eb42d447bb2eed09fb2df212ab2ca1fea
  | 8, 0 => 0xcc9e836fc2be4c71b9bca21d938a2981782e51cd653667d8433ec29136487f0126460bbe1c4a1dc11acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a2040021484038c0c00609a20118180000424c52000000c0501c6060000002314804000012262900654c8048c9404000004018a40200001093148040000000200810000000002102000000000000c000000000000000002026290000000400c5200002806281c6060000000028408000100c07181e548004881404000000000000a00154c0028c0f2a4002440a01800003140a201000000000c20400000c520080000000000000100000048c5201000006281440000000c50088000000024629000000031402201
  | 1 => 0x918240600154d0008c10002a900201818000000002107000000101c40600500c9028c100000000400808009530080304000800908260600000003144040000000628800008004881303000006290240200000000000040064024649818000000000003000008418a4000000100314804002a9000718180000204c5200000000498a4000050085038c0c000000462900000411000e303001880918a6060000011314800000002262900800c0048c1303000000518a4020020480038c0c000018a40100800020280e303
  | 2 => 0xaa400046060000806028c0c00a898040182000001000e2030002c8010a606000001003880c004220042981801402140a303000000000420c000005120080c0020880051818005540085303000000000c20c0000000008414000000001080000000080a2030012a8019260800324c8008c100000024629018015021402303000004801c4060035450008c0c00002026290080091200403030000062902400000000002841c0000120011018015032402304000000800c406000000000840400a010a03181800552400e304
  | 3 => 0x40501c6080000000028404000b20064982000000280e203000008018a4060000000200400006420064982000000180a20300000091924060000000028400004a8a001181800003000a2030002a0910a6060010500214c0c006002460982000003100a203000008418a4020015490008c10000a82464982000000180e203001080910a60600500c9038c1000689804018200081400c9304000a2280046060024490008c0c00409000718200081200063030012248004608000008003880c00a8900201818001614480303
  | 4 => 0x6081c40800000c9300810000010a4210180000000000040000042804406000004002880c0000004051020000010440203000004201c40600000d002880c004092201181800002140e2030000008014406000000201880c00000a0051018000034006203000002800440600000d000880c000010207101800d524002303000006400c406000009001880c0000082071018000040085203001aa48004608000005003880c00000a26010180016244c0304001900919260800344d0008c100060980051820009530002304
  | 5 => 0x6400440800000c90088100000020071020000024402203000002080c40600000c903881000001826010200000324812040000060004408000008001880c00001020110200000344022040000048980408000000a038810000002420901800003400a204000004081440800000800388100000180051020000000002103000004090040600000123248100000100201018000021480203000000101c4080000100324810000010001102000000400a204000000910240800000c10288100000102051018000020480204
  | 6 => 0x822060000000008410000000005081800000000e1030000020004406000008000880c00001a240102000002140a2030000080990408000001221480c0000120011020000034481204000004081c408000000001840c000012220901800003240a2040000060100408000005100880c000010a0310180000048812030000040804406000004102880c0000122011020000010402203000008090840600000c100881000000246090200000210022030000064990408000009110080c0000120071020000020406203
  | 7 => 0xc01040000000100208000000021440c00000000708200000000c11040000000014208000000020441000000004008180000000811030000000190208000000010040c00000004208180000000c9104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x50403020100
  | 4, 0 => 0x171516011415121413120511100f080e0d020602050c0b0a05060908070306
  | 4, 1 => 0x1d061000040b1c00160303040016030b00081b0e04020000081a191418031402
  | 4, 2 => 0x231407210b17220c04210906201500060402021f080715011e03130415051004
  | 4, 3 => 0x20117112a10292800210b13152708020526182104050e101405131b05212524
  | 4, 4 => 0x13142e031005160e140b1500072d00041b0b030613212c1f002b050221141014
  | 4, 5 => 0x143308153201011416310802000207020630130007030005132f0401210e0201
  | 4, 6 => 0xb060704210e01062c15160102201010100421
  | 5, 0 => 0x5053938350e32070b360804370b0501020e14060b36130b0407350534020e13
  | 5, 1 => 0x140804414005363f3e2f3d0521023c073b36390735363a032130060535053621
  | 5, 2 => 0x54a124905013636050b36064805053913043606030547364645440505354342
  | 5, 3 => 0x5136055005013903054f0603364e4a06020149034d3536004c352c4b15420111
  | 5, 4 => 0x55921581457050556085508055442350436350e0414360535130553520808
  | 5, 5 => 0x42030102020513022f0508111303103503353616510549021007000804012c0e
  | 5, 6 => 0x1305395d3605351c5c5b0435130535130036070540051542121c36355a014751
  | 5, 7 => 0x50508000462360761604205075e050b361512085f041000350514025e360505
  | 5, 8 => 0x5068010302670035660e3b36003b3665131c0b1336056403631410350414351f
  | 5, 9 => 0x72710b0002700551056f056008006e350e55361f0535146d6c6b6a2f35690601
  | 5, 10 => 0x2112777642333601053412053605050e041301357503740b0073130503145832
  | 5, 11 => 0x1004702140537026f7c6d0507517b360b10517a797805053035030036100516
  | 5, 12 => 0x1101023633330435360b06142113060505350414103602160535037c142f5101
  | 5, 13 => 0x3040500362e051c080280390136350508357f2e4e35050835057e1603080b7d
  | 5, 14 => 0x36057a8235100010020236050401210501811015063616023502355102050536
  | 5, 15 => 0x163535130887863535850b057a0514002e013636050508843914082e0e360683
  | 5, 16 => 0x351078025a0210358b0505016c15056c7a350313038a21897e2f05883601767a
  | 5, 17 => 0x1607130e138e00073b0515330806130405101501048d010e000802058c080700
  | 5, 18 => 0x36010b051c360b5e0b0b137a080503360836363533040521350b2e5105361f05
  | 5, 19 => 0x513010b05020212020b1632071400360e0835011006078f3515351102143604
  | 5, 20 => 0x50051000535420052353603060205354204007e050505161407041414211006
  | 5, 21 => 0x4202944505130593019201067c057605910513007e0503033605060590761304
  | 5, 22 => 0xb04132f131404001400920b0b00423636210105030310360005047676167c0b
  | 5, 23 => 0x336003508360505059305957c35057c02010305031305020b354336070836
  | 5, 24 => 0xe0b1f3505083602025105036c367e3636910b1502130b2135360e6b15120005
  | 5, 25 => 0x20b01167a14025e05970396030421327a043536050513051013020e0405
  | 5, 26 => 0x20311350e360335350107
  | 6, 0 => 0x391235a37aa2560b98a1788a88a03212999f9e359d45129c509b9a4551999876
  | 6, 1 => 0xb1af7e12b0afaead3092ac99abaa5192a9a836a7a73232a635a5123532a47a05
  | 6, 2 => 0x9b9d78328a56bb3678bab9b8b7b6053612b5305050b3b43205b3121299b235b2
  | 6, 3 => 0x42c0bf35bd5199be510530353505399cb4ab88369d0b12321243bdbca2569256
  | 6, 4 => 0x92c612b592c5053236b64243359905c4507eb3357ec3b2357ab232c2a835c1aa
  | 6, 5 => 0xc551b2b99cbab8bd7836361212ab8a39cabdc988c1c9b2923550c8bd12a4c712
  | 6, 6 => 0x32350592aba635420530c07a0536cda0cc427e923235b40542cb569988781250
  | 6, 7 => 0x36d18f1332883235c7b2d032a7998832c33035cfce76453232363205a6059835
  | 6, 8 => 0x50a0a73236c8057a51d25132b9c2369d42127888cd12c1358f12a70536363278
  | 6, 9 => 0xca42363505351236883632123205c4b312357a12129a42c9b298d4d336359888
  | 6, 10 => 0x98cd0b3505c39d42b2ceb47676d512ad0ba4569fbfabb98850afce7878d1059d
  | 6, 11 => 0x76357630324278328836ab12d645aa93923699927a9d503530a5b59b929a4591
  | 6, 12 => 0x120578b976051212af51435678508fcb3692354236b74292c632b4a732a03239
  | 6, 13 => 0x511299d81332d7a63950358f429c3632c9aba77632a01232a693bd35998a05a5
  | 6, 14 => 0xab98b8bd9912c412763935c1367888d9a630a41235c73043a0513250a17ed532
  | 6, 15 => 0x59d7e05b1b4b37a320b12b20551501235761205761312120588b4b79351c5ba
  | 6, 16 => 0x7a1278323513437e05058836d33539515650359878da3236367639357a390512
  | 6, 17 => 0x567ea07e12323535357e3213ab5012763212365176124236327ab95035565036
  | 6, 18 => 0x1212515151bd7e3605123676121212363551367e4236db35353556b7ab7835d3
  | 6, 19 => 0x5363505363242125105323636a73605b19add3512360b351212323236dc3013
  | 6, 20 => 0x3505320542353205ca7812125051054232503205b432883612353636b6053298
  | 6, 21 => 0x32781256367642357836353532323605353205127605cf323205b65105053635
  | 6, 22 => 0x5132
  | 7, 0 => 0xe7acdde8d29cac12e8e7e6e5e1ace4dde3e1123230e0deacd2e2d2e1e0acdfde
  | 7, 1 => 0xddddea12dee7deece2ebe932d2ddece912ddeadeebe5ebac30e9e0ddaceae9e0
  | 7, 2 => 0x1212e112e8acd2dfdd32e9e0d2e7e5e2d2e3e4e7e1e6ecacde12e7329ce5e2ec
  | 7, 3 => 0xdd123232e4d23012acd2ac32d2ace1df32e6e5de32e5ac121212e9e4e2d2e29c
  | 7, 4 => 0x12e9ebece2e8e7e6dd1212dee7dde6e9e09cd212e632eae4303232ac32e3ebde
  | 7, 5 => 0xeb32d2e6d2dfddace4321212d212e5de30acd2dddfeae4ece59cdd3212d2e8df
  | 7, 6 => 0x32e312dd12ac321212dddf32ddeae932dde7eade32e9e012ece11212e41212e2
  | 7, 7 => 0x321232e132123232e43212e1d2d2df32e3
  | 8, 0 => 0x30309c309c309c30309c309c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 8 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 8 s ws hint
  | 5 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 6 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 7 => checkCutEntry dom_21 roots_21 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 303 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 288 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 303 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 (range_split z4_192 z4_208))) (range_split (range_split z4_224 z4_240) (range_split z4_256 (range_split z4_272 z4_288)))))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 840 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 832 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 840 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400))))) (range_split (range_split (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496))) (range_split (range_split z5_512 (range_split z5_528 z5_544)) (range_split (range_split z5_560 z5_576) (range_split z5_592 z5_608)))) (range_split (range_split (range_split z5_624 (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720))) (range_split (range_split z5_736 (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832))))))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 447 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 447 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 106 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 106 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (18441771862916355535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129988__k11_aux

theorem PEqualNP.Outside.V_meta_129988__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441771862916355535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441771862916355535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129988__k11_aux.upper, PEqualNP.Outside.V_meta_129988__k11_aux.lower⟩
