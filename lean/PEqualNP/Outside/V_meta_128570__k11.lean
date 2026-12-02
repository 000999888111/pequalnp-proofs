import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128570__k11_aux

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

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xff00ff0033003300ff00ff0033003300ff00ff0033003300ff00ff00330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffff333333330000ffff333333330000ffff333333330000ffff33333333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x8033803380338033803380338033803380338033803380338033803380338033
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc0ffc0ff00330033c0ffc0ff00330033c0ffc0ff00330033c0ffc0ff00330033
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0ffff33333333f0f0ffff33333333f0f0ffff33333333f0f0ffff33333333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00330033000000ff00330033000000ff00330033000000ff00330033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f000ff00ff00fff0f000ff00ff00fff0f000ff00ff00fff0f000ff00ff00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc0ffc0ff80338033c0ffc0ff80338033c0ffc0ff80338033c0ffc0ff80338033
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f0c0ff00330033f0f0c0ff00330033f0f0c0ff00330033f0f0c0ff00330033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0f0c0ff80338033f0f0c0ff80338033f0f0c0ff80338033f0f0c0ff80338033
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_42
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 34), (40, 32), (42, 34)]
def r1sG : List Nat := [2, 8, 2, 40, 42]
def r2sG : List Nat := [0, 0, 34, 32, 34]
def mpG : Nat := 0x1f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6355
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7014
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

namespace S_50
def pairsG : List (Nat × Nat) := [(2, 0), (2, 34), (18, 16), (48, 16), (48, 32), (50, 34)]
def r1sG : List Nat := [2, 2, 18, 48, 48, 50]
def r2sG : List Nat := [0, 34, 16, 16, 32, 34]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55191168614400]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf58754edcb562de1c0eca5b5a7e781e89d91fdab639ee085
  | 4, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a0008000940000000000000000000280028000500000005200020002000340014000000028000000280004000400040004
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3a26b03229a10d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff81c3638f27
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc80373772322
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 5 := S_50.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (6, 4), (12, 4), (7, 5), (13, 5), (7, 15), (11, 15), (13, 15), (14, 15)]
def r1sG : List Nat := [2, 8, 3, 9, 6, 12, 7, 13, 7, 11, 13, 14]
def r2sG : List Nat := [0, 0, 1, 1, 4, 4, 5, 5, 15, 15, 15, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe655be25d79b14538bff61e701fe07c0
  | 4, 0 => 0xe655be25d5ebc1265a09177657e3d3b0508a7f9116bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa00ff8080a0a03333ff00cccc5f5f
  | 0, 1 => 0x5555aa00f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2143215324332103
  | 4, 0, 0 => 0x2143281a428194281742174481764
  | 5, 0, 0 => 0x28174
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7cc1551405c04aaeaab55a3f
  | 0, 1 => 0x833688df0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcc0fff00fc00fff00f0003f
  | 0, 1 => 0x33f00ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 34), (6, 4), (12, 4), (6, 38), (14, 46), (40, 32), (42, 34), (44, 36), (42, 46), (44, 46)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 6, 14, 40, 42, 44, 42, 44]
def r2sG : List Nat := [0, 0, 34, 4, 4, 38, 46, 32, 34, 36, 46, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9456f185ee23c8b528307633677dc1a
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222200002223111000000002a8000002a80000000005555aaaa0000000141400001414222200002222005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7574a8e4a8c46884
  | 5, 0, 0 => 0x7514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa92500fd207ff80a7856d02d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x29bd64c4001bfe4e78d643bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff76d4afc59b7b699eba379c7bc1298c2cf1c653
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 48, 52)] (by decide +kernel) (by decide +kernel) low_50

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 0, 8)] (by decide +kernel) (by decide +kernel) low_50

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (24, 16), (48, 16), (28, 20), (28, 60), (40, 32), (48, 32), (44, 36), (44, 60), (48, 52), (56, 60)]
def r1sG : List Nat := [8, 12, 24, 48, 28, 28, 40, 48, 44, 44, 48, 56]
def r2sG : List Nat := [0, 4, 16, 16, 20, 60, 32, 32, 36, 60, 52, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x130daa9c
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11111111000000008888000088880004444000000000002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cbcc88b77332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3ce20a20f32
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 34), (3, 35), (6, 4), (12, 4), (7, 5), (13, 5), (6, 38), (7, 15), (7, 39), (11, 15), (13, 15), (14, 15), (14, 46), (40, 32), (41, 33), (42, 34), (43, 35), (44, 36), (45, 37), (42, 46), (43, 47), (44, 46), (45, 47)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 3, 6, 12, 7, 13, 6, 7, 7, 11, 13, 14, 14, 40, 41, 42, 43, 44, 45, 42, 43, 44, 45]
def r2sG : List Nat := [0, 0, 1, 1, 34, 35, 4, 4, 5, 5, 38, 15, 39, 15, 15, 15, 46, 32, 33, 34, 35, 36, 37, 46, 47, 46, 47]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 3
  | 5 => 21
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdd2862eded885cf3c329169
  | 5, 0 => 0xf57e7fabef72843cec38a7d3ec10465bcb17515ec6197f3caa5426cca49e7f3a8e29ddb7859250037167d63b6affe49964175001519149694da2ae7e4cfa1b32496a51f51e8492181be856000f49110e08e11f6c
  | 6, 0 => 0xddfd62dfcec1e1d5cb56f506c859f033bcaa8a54aeeb5503a7be4e767bde9db2578aea253f42ac8c3c08d023
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300003333ffff00003333c0c00000c0c000ff000000ffffff00000000ff000000ff00c0cc0000c0ccaaaa0000aaaa
  | 0, 1 => 0xf3f30000f3f3f0ff0000f0ffaaff0000aafff0f00000f0f0cccc0000cccc0f0000000f000f0f00000f0ff0000000f000
  | 0, 2 => 0xfcfc0000fcfcfff00000fff00c0c00000c0cffcc0000ffcccc000000cc00bbbb0000bbbb
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x308a04184044188204
  | 5, 0, 0 => 0x189903a8c4e581462780ea61300751898b828d604914685808a313d6051aca022984c58146e5808a31316d51b007228c4b02946201d2a3120075
  | 5, 0, 1 => 0x312c135188a03a8e4228146c5b48a3932205
  | 6, 0, 0 => 0x362c04500c4b025462ab160600c4858147413160600c4b28146262c04600c4c01d46262e2061898b01d872131606
  | 7, 0, 0 => 0x3131605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccc8515ff90a2800cea00001d75ffc0001fff8a2800cebad547b2c
  | 0, 1 => 0xccfbf959877fd6aa3fbee61dfc03337aea6788028cf101fe61c280
  | 0, 2 => 0x3fcfffafffffca330406bffffffcccd0007767bae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc079fffc5fffc0fe0007e17ffffe2861e07a003ccfe18554fb2c
  | 0, 1 => 0xfcfff9fffffffebf7ffffe1ffc0f33f86000000000f001ff81e800
  | 0, 2 => 0x3fcfff87e1ffc00300061e67f0c3c0f400576fbef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 49
  | 6 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe2c5380fe0a371cec9d7853ec42ee19e10fead8dd076d0fd69f7b6dd05e30bdc20ac5b3c122afb3bd30e03dbababe11b999cc26b294bdb4ad142de7aa5e4b1ca835d8cba3f6597aa14c22e198fa57c19292661f8a87be4a8a2428ec7fec20777c1ba1ea7b86ccb67923caef70f3e33f6e3f6b906ce020e06c1155b966782f3e577b06f9515ca51f5075f8874d09940e4617139e432eb0053dfb47dc3b576e7937bfde28362a5f5633f32efb3029c4c72d8b3d5919fcdcbd18d1728816b4c83a141ca229
  | 6, 0 => 0xec19ac9ce9475e4de2354b11db303c9fd975ad84d37ae575d0d157b6a2db35a4a088bb9f983672418151f4be7f3856a26bca2ef067219c70499cf9b33c6da0a33b576e792db83c572c66de4116f3d7c014f99a1c14de6d040feec94e0bf0396e058fe465058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1010610140101021010e10084101000000a100c810006100000010000284100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x70b7a9181a1351491909872265243210
  | 5, 1 => 0xa10c3b7865a4cc2bc
  | 6, 0 => 0x162266266226222626622221216
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 34), (6, 4), (12, 4), (6, 38), (14, 46), (18, 16), (24, 16), (48, 16), (22, 20), (28, 20), (22, 54), (28, 60), (30, 62), (40, 32), (48, 32), (42, 34), (50, 34), (44, 36), (42, 46), (44, 46), (44, 60), (48, 52), (50, 54), (56, 60), (58, 62)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 6, 14, 18, 24, 48, 22, 28, 22, 28, 30, 40, 48, 42, 50, 44, 42, 44, 44, 48, 50, 56, 58]
def r2sG : List Nat := [0, 0, 34, 4, 4, 38, 46, 16, 16, 16, 20, 20, 54, 60, 62, 32, 32, 34, 34, 36, 46, 46, 60, 52, 54, 60, 62]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 118
  | 6 => 135
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc7d744b826e790
  | 5, 0 => 0x8609b88685f9061b83470c267e6759967b57183c76be56b96e83df5d6e31569b6c73d81e6c0e5ac06556dc7d630e7c2b62026a24614413c86112ac83611079bd5eb3ccf55d3a2cd05cab52455aea7fe15a3862225953b3ff581566475709aa0954df598f513642ae510f466e5007a29d4d553e544a70dfc0489c8e6a40e74bdf3f6de0e93eb9a5c63def573e3d6d7a4e3d6713523d2b0f413cd1cc4f3b845ada389b879837233e3a34a95748327f06ce2f3c72bb2eb85ff82ccd53c72c23c3b82b7272bc2851e8f4276d3ad1262eed19255adc7522f8e06116102f2d15aac36c13d7e10b1210bf440d8767bb0d397a5d0cf4adc80aa9338a02e4069400988da0
  | 5, 1 => 0xfd04ad03f96939e6f7ac6f8df7a4940df491f4fff3746347f21e370cf0ff2ca7ef8549cbeda1a488eb34814ceaa59e17e92639b5e8418b92e7d07f26e7033ddae53ba0aae3cd3122e2f1a88fdfc3b5f8dd996b19dd918f99dd06382ed91d3529d8c2ba5cd14b7666cf61b1a7cef26c7bce5bb87ccdbd7ab2cd48c652c5ceb85ec3abbc83c16cde61bfcd47a0bf8283c6b5ea05f8b448b408b2e562a0ace1ede3aa4b6cf0a1cbd823a01cbcfaa00c0a8f9cf4933c9bd7018499970b1d987a5e0a95bd750392cee96f9091a95c8ee70f248a791d1188fb9ec3
  | 6, 0 => 0x7a39868477c6a69974685c7d6d4e52e86c23fc0868cf341767ae6a496787a0be65007d2a6304fc6861920126607d8c905e0f38715d0ee82a5cb7dc245a55580958e11518582b078f5520dbb9510f466e4eddb08a4ce1e6e64c93db9b4baf2d784a70dfc047fdffd5473ad30845cf3fe9456314314453100342a4d7b041add2ab41782dc641453e963f2ed2b23bdb18913b0dd74538eb2da8389af75a36c831cd3392251531c95a622e1ebf902deafb6129fd525229186e5426448e6124da80472470867523c4c7a82398703b226651e72078518b1e20ac6f19b565d91943b97d17b655ee12a146701131d2540f9f7bc20f0569e009f49f6305ae739b01faf53b
  | 6, 1 => 0xeff19a92ead57825ea1070e8e95bff10e718df22e55f6f94e3fe4f6be02c2911df8881bcddb90294dc4a21ccda3f6721da2bf89fd9d1d6f1d7c1ea25d6aa553ed25ff08fd0c273b1cf61b1a7cb5264adcac8f024c6834aacc6330426c62e3ea9c3c15dcbc018f42bb90b1695b88e7d9fb81aee53b28a5633ae1cb33dadf05bd0ad39bea2ac1fffb2ac1b3a35abd77041a9ad1fc7a4e5cfaca3a24136a16944b89e8d53559e7b792b9c0957f79b89bde99aa2ba4a99ac43889850b4ea98029d5f944c8af89409aec993dd575c93787a548d694dd08c26b56e8c218fa68ac78e468634cdb68386263080a3dd05802e5d237d1800dc7b62296b7b57183c7b35d1fe
  | 6, 2 => 0xff632e55fd38dddbfd04ad03fc7971e2f67be79df64e657ff4d5c5ec
  | 7, 0 => 0xef945754e8572463d1229a47c872f5e8b88e7d9fb0c2758fa92b7524a4e5cfac9e7b792b9c08994085d3f3cd7d2307bf4a8681083ee011902e36920a1a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000015554000155540002a802a802a802a804444444411111111aaaaaa00aaaaaa015555111000000002aa22aa22aa22aa25050505050505050
  | 0, 1 => 0xaaaa0000aaaaaaaa015401540154015400000002aaaaaaad555555500000000a0a0a0a0a2a2a2a355540000000000028282828000000004444444444444444
  | 0, 2 => 0xaaaa000000015554000155544446828282aa828282a85050505000000000000aaaa0000aaab4141414155555554888888888888888d555444455554444
  | 0, 3 => 0xaaaa0000aaaa0a0b4141414141415556aaaa8282aaaa8285555000044440000808080808888888941410101414101028282020000000005555555544444444
  | 0, 4 => 0xaa00aa00aa88aa881414141410101012aaaaaaa80000888d050505040404040a0a0a0a0a0aaa0ab10011001111111100002aaa800028285555545400000000
  | 0, 5 => 0x2222aaaaaaaa00000001555511122a2a2a2a2222222000055550000444488888888aaaaaaaa00000001111111100000000088888888505050505050505
  | 0, 6 => 0xaa88aa88000000015555555554015402aaaaa80000000005555000055554444a0a0a0a0a8a8a8a80001555400015402aaa80002a8000005050505050500000
  | 0, 7 => 0xaaaaaaaaa8a8a8a8141410101414101282828a8a82828a8d5555544000000000a0a0a0a0a0a00015554000141400002aaa80002aaa802ad454545400000000
  | 0, 8 => 0x22222222000000015555515155555152aaaaaaaaaaaaa80555555555544554400002222000022235555555541414140000002a8000002ad555555555550000
  | 0, 9 => 0xa0a0a0b5555555555554140080808080808080d55555555555444400220022002200220000000001540156a802a802aaaaaaad454545454545454
  | 0, 10 => 0x5454545450505050000000000000aaab5555551155555512aa22aa22a802a805555444455550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc14004406080804
  | 5, 0, 0 => 0x41829910a60305121d46051220ba860a2488d5180088e26a08305122146160a00428c0c14a885183c29210a3030522514289104c6a860a4888d5180c80100a3c0081c3546060a2c428a0a244075
  | 5, 0, 1 => 0x207131aa303054621430500886a98181829a5181400842a803050021461f0a00428c0c14f0853a0828010a30e05004545010a003a8a002038e50c1491b1aa083053421460f0a2442860a20a0d5
  | 5, 0, 2 => 0x183c0081ca182800ea5460a0a4542864e0040d530180071ca300081c5d430022386a820c04280504180081ca702801035460f0a00428c0c1442654a1828010a182802235460524209a980c152075
  | 5, 0, 3 => 0x18c428022a30305344546060a48da8c0c1581150c149081aa282885035430500217a98141400750c1401b1aa28280223543050021728c0c156945181400858a3030524454505002152860a015aa5
  | 5, 0, 4 => 0x18700081ca182a410355a0500206a8c1414414562140081aa1829a1035450524206a8c141449151e144281aa182b01035430566206a8c0c152115300830500a3c2802235460500219286242070d5
  | 5, 0, 5 => 0x18189081ca083050045478512206a8c72140085181829210a282b800214288504c6a8c140088e514dc28010a602800e4d4280224c6a8a0a203a851e149081aad9a860021450512206a8c0a454135
  | 5, 0, 6 => 0x18182887ca30505242141820a00428c1e14428518182bd10af030500214c060a1d428c0a214175140040e1aa1829150354c1c0a003a820c144285183c28022a3030510ed463a0a008a8c0a008975
  | 5, 0, 7 => 0x78500206a8c0a20a13574140081aa140082e354292104c6a8c0a248935
  | 6, 0, 0 => 0x1818280110da10c1414008630305050021800c0a214135181828011058605002098d6803030510a187860a0040d60030280224d46060a0042961828280101d8c0c0c0040e680303050045800c141448857e3030500218c0c0c140086
  | 6, 0, 1 => 0x18182885035a10c7414008688303050021800c140040e5003030522a14c0c0c140076184030510a186060a0088d6180830500218005002098d56c30186002186100c1401166c30280104da0060a0040d618182891045800a0a004075
  | 6, 0, 2 => 0x803030512218606002088e600182885035400c1e14008518d4305002186460c1400860060305001d400c0a0041750018280223548060a0040d60008305002146030c0400868a3030500218603201400866c30305004586010a004136
  | 6, 0, 3 => 0x30305124546100c1448860c042801035860f0c140086182828010458605002039361818292103586060a0044a60d24280103586030c1401160030289104d460a0b2000861818280111da00c0c1580866c182801035860602140116
  | 6, 0, 4 => 0x182891035610c0c14011630303050045800c002071351874805002186060a203a860c149001035a00c0c0040e60c1402b103586100c14d08618182891035800c0c14414506182801035a10c0a004136001829210354c0c0a004136
  | 6, 0, 5 => 0x9c303050021800c0c0088e51874305004586100c0428061840300103986060a0040d618182801135a60c0c140086303030510a1800c0c1401151818280112d8305002038d63030e05002186060ae000866c31885002186066e140086
  | 6, 0, 6 => 0x6c30505002186060b2001160030305242146060a244076003050510a1460a0a0040d600180081c354e860a0040d61814008224d800c14140115181a485002180060a0040d51816400104d8606002070d6841828010358c060a0040d6
  | 6, 0, 7 => 0x1818280231d8305900040d618280850021860f0a0040d6181828822a18c0c201828061948305002186060a480086181a88500218c0c0c1448861940305002186060a0158860028280103546060a0044f60c140081aa988020c140086
  | 6, 0, 8 => 0x6060214007618180080e39800f0a0040d518182d400218305002088d63030305482186060a004536
  | 7, 0, 0 => 0x1828010355b0c0c140086003030510a146060a0040d60030305004546100c1400860030280104d600c0c1400861818280104586060b20008600305050021400c0c0040e518743050021800c0c140085843030500218c0c0c140086
  | 7, 0, 1 => 0x1818280101d800c0c144885180c3050021860602140086
  | 8, 0, 0 => 0xc0c140085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa2c0001e15fe033d74a95162912fffffa5e5c0803bf7eff8687c78
  | 0, 1 => 0xf0afffe6145ab4003efffff82000d0faf5e14080034000051654ed
  | 0, 2 => 0xf50001e15fe48343e3ef9782000f500fe1a1f7fd74d5897977fed
  | 0, 3 => 0xf0aff0e1a1f1fff6bffc7855680000a9da001f1a00000007ffd6ed
  | 0, 4 => 0xcf5fbffe5e0a17ffc10906854680d0f9fb04953b43d403c7ff0200
  | 0, 5 => 0xd1fbfe001f7b7cbeb7687a806da2cfbfe00153b40014897978387
  | 0, 6 => 0xefd0001fffad4bffc1007857fed0d0f9fa1ea014bc2b5800687c00
  | 0, 7 => 0xffffdfbe5c0e14347e3d7ff8200f2f0701e15f803c2bfd6d7e0000
  | 0, 8 => 0x5d30401ffdfff7ffffe97ffffff0d10025ffff9e0000016fffff80
  | 0, 9 => 0x30ffffffe140c1817ffffed102040000052b73d7effd7e7cfd
  | 0, 10 => 0x57e7c7800000fffffffffbf74a97977f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6ca0c9f01fe033830205365ffffe0ff81fd9c193bb38327f87c78
  | 0, 1 => 0xf80ff3663e7efc0007cdffff064ff0fff7f01c003fc38305365064
  | 0, 2 => 0x7f00c9f01fe6ffffe3f807800407f00fffe1ffed64d7cdff67fe4
  | 0, 3 => 0xf80ff07fe1f1effc3ffc7c07000a60a0c1fc1f183f838307fff064
  | 0, 4 => 0xce0c08001e0013fff83fff87060ff0fff70c101001fc03e7fe7064
  | 0, 5 => 0x131f360003e029be83203f8064a6cbffe00000000007cd8078387
  | 0, 6 => 0xeece0c9fffc193f838207c07f80ff0f8f00fe0193e038007f87c60
  | 0, 7 => 0xffff8f80180e13fcfe3dff6706400f0709f01f003e03fcdffe7064
  | 0, 8 => 0x5934001ff9fff3fffff27fff0640130037ffff1f007c01ffffffe4
  | 0, 9 => 0x707ffffff000c1c1fffffe41131f360003e6f3837edffe7c7c
  | 0, 10 => 0x7fe7c7c0000037fd9ff93bb38327f67fe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 85 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 85 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 85 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 85 then wireAt i else 0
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
  | 4 => 4
  | 5 => 161
  | 6 => 258
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2ca7dc46502b882339328ca2d93f0a5
  | 5, 0 => 0x5be37f3158a2f14956ee5c0a568cff015520dbb95137034b4efb8ecc4df9d3374cfad8264c93db9b4c27f7374baf2d784abed99b48b25dcc482203a6473ad308444b92d341d33a333b0dd74539b957ce36152b56338071d9320b92fc31cca9f431c95a6230abf9e2300ad86e2e36920a2c14d1472beb92b12a1beedf2583e21c2446d086233f3a9822b8bf84228a024e208bd83a1f94676c1d857adc1bd02c961a3d9d9119d4c67b19640d9e18044fc917b655ee179925ea15c22ec61580eb561404bb70132b82f4132b623c11904abf117fa3d50e910dd50c99170a0bd6997d0ba50fe50a97b53a098b3ff007d2dea003e57afb038ba2ac01bb2a8100ec874e
  | 5, 1 => 0xc00db739bedcb848bdf73368ba459516b88e7d9fb6bce268b2fa5377afefd75eaf79afcdac1fffb2ac1077e1a9f7b89ea9a85b4fa92b7524a871d1e1a75340f7a540dc19a2947bdba1f1117fa050f84aa01a1a5b9e7b792b9c611abd99944c5d9739c829944c8af89255111d91f9f0a99070b0a28e6c59458e273e0b8dd2e3aa8db2054b88a5567287de0d0b87b77036860715e785d3f3cd83706a1580fee972802e5d237a3986847a27641178eb17d278a42ebf778a9a3375f683a5745954d17183a066708851866f3687ad6d5f90896af18b056ace96a36ac8e4b768d84e0868cfb528682791b8663afbab6414881162c562406125490b5fb335c95d7795bf
  | 5, 2 => 0xff34a6effa297dfcf9ab0571f9185dc8f46c93dcf149d6b3f0d0b6beeea55f0ce9b2a30de8572463e577588ae4537499de77c993dbe31016dbb2f321da2bf89fd86d76abd80a37dcd7a932b2d60b7d9ed530cd1bd2377178cf92e45dcc76b31ec938923dc8a72f61c6330426c23921dbc1c6abdbc07e7189c075afcbc066ee06c018f42b
  | 6, 0 => 0x3ee011903ea55e613d8f87223d28e4263bd653143926cec836fc7e4e364db460344a9d853430462c33f562683330c9512e36920a2d8b32a72d4f1bbe2c14d1472bcc83902bbf7ee429e206dc29a42bec2957f7c728d6cd9d27dd5e9b2633abdd244abdba23e0f2e022dd9ca420b8053b1f7c0f2b1dec13431c40c5291b5608241abf16cd1a9e1ee91a3d9d911a38d81417ed39a715d62bce15437603133c174a12e751b312c26cda12ad228511b6feb8106662df0fda308c0fcbd32f0df60a700de22c090d603d620c99170a0b5e997d0b281df30b120399093543240838bf6e06c6225404ef2b3004e11b64040787cf02587f5e02274ca800ec874e0043396a
  | 6, 1 => 0x8895658687271ee186b9d330861b12ef85d4c82285d3f3cd84dfda79830851cd8176b9758159b52980d0325e7f6bd04d7deca0477dd10da07db42a847d2307bf7c97b3847b4d420b7aa9ae6b78007311742b8c4572ba69b972aece1b725c7890709df2ce6db4f8616d738d9169f158c168e5567067f615726735fba766a0421165eb532365055402616ad6cd5f32b75e5e5d17965dce554d5d17c2825c4358d9586bdc58581a250b546878094e0866dc4d54d3a94cdf4d914c8498174bd84eaf4bb708f84af572c74ad47ae34a8681084a7d49104a759e844a5d770a48e9f6c2464ecf0e45093d404255803b4236b40841c788de41198cc140d4c2e93f087e6b
  | 6, 2 => 0xc17fe893bef25990bea2891abe66fc16bda61440bd4a6355bcda4e93bc7c23c6bb3a59e8ba459516b9f5ec8eb9d7929eb89ae6efb6cffbabb6cb362eb6ae9b28b29a675cb26930b2b0f3a845b0c2758fafb786ceaf93ea70ace0a7a0a962e3a7a92b7524a6ce19d9a540dc19a5170262a48f84a6a4310341a403bdbda292d48aa2130047a1bc92ada02e1763a02930db9f91547c9ec973069ec082bf9eb9aac29cef1a329c08994099ffdb2c99f2e1fe988dc7ea984e124b983a311f9564aadd9560467f9373b4d791ff336591b556ad915cd87790cb0ee88f4fdf338f166cc68d99ad0a8c8082e88be7ff488b32a04a8b03fdee8a2be4648a016f898973a603
  | 6, 3 => 0xfd6d7d12fd4f6edffc761294fc0dce55fafa2682f9219bcdf89ee378f70f6671f66b0519f65de482f5fbaaeaf5f6e56df5584717f4d7710ff438b0cef4275665f424b3c6f416a3faf34d38eef2c01547f18e07f4f115197fef945754ed2bffb1ec84f775ea4e3e79e96adfeae8572463e7de3c41e707fc9ee640298ae36f554fe276f2b0e171decde12916b5e106bd8ae0d1f76bdec720cedde55a01dc5800a5db93678edb726faadacb947adaa5b390d92b8a6bd88a11b3d86d9421d70f1a9dd6177c6fd54d5e5cd4191629d3df5d00d1229a47cff6be27cea83d2cccad6bd0cb95339eca011d10c872f5e8c79a7315c492eaf1c355d57dc2a3927fc28d1a22
  | 6, 4 => 0xfeb5ff2afdfd34e7
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0cee96adfeab9f5ec8ea21300478159b529616ad6cd5f32b75e4a759e842957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc1104c1100c410041104061000610404101c8100061010e1040e100021020e10102100000050a101c8103061020a1040210184102c81040a102000030a100c0101c41010210400004000010000200000
  | 1 => 0xc51048510485100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x81000
  | 5, 0 => 0xd219140f04600338d30b2c820a2462010c3087185044043
  | 5, 1 => 0x1032585805c33081025945463111101cd5074ca3820864c2
  | 5, 2 => 0x3c250b5021110c445809359209338e00334655758825708c
  | 5, 3 => 0x4133034cf60f5d26420032450932452480510d6148495141
  | 5, 4 => 0x4250c0831400c359828b4cb4c84d54160165d518b20628c
  | 5, 5 => 0x6
  | 6, 0 => 0x2830030d80920820c30820400d50c12502956830c00c30c0
  | 6, 1 => 0xd779d09c68828330d0835422014c00c704568300021b0c8
  | 6, 2 => 0x58100308274021001304804408a0c820208d0c0603206082
  | 6, 3 => 0x84924420d82002c20850020842036207cd0811c20020c3
  | 6, 4 => 0x8c5410430832025c70810c05820a101b301201343111088
  | 6, 5 => 0x8258009b0031030d62010c04828804030530c30961010cd
  | 6, 6 => 0x800800cc2830c714038301610101d09508301a083080
  | 6, 7 => 0x8374000321a4c20430c00020c34820d42000c80c30d70c0
  | 6, 8 => 0x1b
  | 7, 0 => 0x20c00c3080001083003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 2 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 118 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 118 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 135 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 135 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 34), (3, 35), (6, 4), (12, 4), (7, 5), (13, 5), (6, 38), (7, 15), (7, 39), (11, 15), (13, 15), (14, 15), (14, 46), (18, 16), (24, 16), (48, 16), (19, 17), (25, 17), (49, 17), (22, 20), (28, 20), (23, 21), (29, 21), (22, 54), (23, 31), (23, 55), (27, 31), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (40, 32), (48, 32), (41, 33), (49, 33), (42, 34), (50, 34), (43, 35), (51, 35), (44, 36), (45, 37), (42, 46), (43, 47), (44, 46), (44, 60), (45, 47), (45, 61), (48, 52), (49, 53), (50, 54), (51, 55), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 3, 6, 12, 7, 13, 6, 7, 7, 11, 13, 14, 14, 18, 24, 48, 19, 25, 49, 22, 28, 23, 29, 22, 23, 23, 27, 28, 29, 29, 30, 30, 40, 48, 41, 49, 42, 50, 43, 51, 44, 45, 42, 43, 44, 44, 45, 45, 48, 49, 50, 51, 56, 57, 58, 59]
def r2sG : List Nat := [0, 0, 1, 1, 34, 35, 4, 4, 5, 5, 38, 15, 39, 15, 15, 15, 46, 16, 16, 16, 17, 17, 17, 20, 20, 21, 21, 54, 31, 55, 31, 60, 31, 61, 31, 62, 32, 32, 33, 33, 34, 34, 35, 35, 36, 37, 46, 47, 46, 60, 47, 61, 52, 53, 54, 55, 60, 61, 62, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [65125578964992]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 136
  | 6 => 1355
  | 7 => 1483
  | 8 => 348
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x44ef66de
  | 5, 0 => 0x7e62f61a7e523d4d7e2718977ce33f1977c0a7fe74e85c0a74d3f8186eb321426dcaa4716c2576df68dcbfb4683ffde9676bb8c46703df79655d4fe565067eb7649c8585642b938561c4981e6173fe6e60a0b50a5db1eb225b4e57af5b3040c85b29eb905af9946459d5acaa597079da5626cf6855515742534e8374510d27724fc6889d4e34db7e4d02581b4cd75e004a5d7c0d459a28ef44309fc740049e693dbb7a953b2b82fe303629cd2baf86b42a0721bd28645823272ed5c9265c3ce626537a0b1e711ce01e3f6c081d3e1ee11b98d0ec1a2004141839e6350d70654f0c645a6d0bb6f39909957ccd0890750b07ede7d1078a0de8071fc11c06aa0113
  | 5, 1 => 0xebea277feb31eab8e98a95d6e4bdc16be4b88ef1e40d5bfce3d6b705e305acc5e27ca38ce1262e87e01ab265decf40fade953d05db4a272fd4c13dd2d3509377d1f685e9cfeb57c4cec92c54cd7018a6cc56916acc2e4c62ca9cc55abd59db70bc2c1f3bbbfec185b5f9842ab5457bbcb4a0e1b6b3f5fba8b2c004f8af8e2527ad7827beaac56720a9eefb2ea7a9348ba6bb24aea397de1aa2033c73a0c63e9c9e34a9079d49c9a59ba4115299f66067996ad2d59945d9269931977a98e7c64a97ec0b649769a54d96ecaf499653d5bb9532af4a9334095491262c628d9a08fc8c0c846c8abdd0de889022ca85cd714985377f8d83ffa86080ff648b80eac087
  | 5, 2 => 0xfeef05befd8bc300fb5ebf11f88650cff6fa0d0ff63da7a8f4c5f901f42cf26a
  | 6, 0 => 0xd16f1290cae8f810ca3b5de0c910a680c4eea120c3ba29d0c04c6be0bfd10560b7fbc0d0b3c9f000b1003970ae3b0660a5233d10a3ea5350a2c50cc0980610709141e6f08f8425408bb0c7808a56bdf088e707508635ee1085a9db108265c8d07fc284207d7695207bf09cc078a0de8077a496707785c610759a7c0071bec2e071ba2a506e8e2c8058251bd058120420578731d0550e1cb04bd679f04ab5bb50498a6dd044a9e1c0420edaa040315a003f966140353a1310349dee50322216703213ed402a2d8b3028d918e0228cc3801e51bab01aea0f0018e00230141c2220105604000dcf06d00cc359400c1ad2b008cb68b007b553d0056154c00517073
  | 6, 1 => 0x1856caa11804206b17f36d7e17d3eda5177746df177268b416fd2aa316e2ff4416a6b820168a082116789e8716720d44166fd2131662ad7516261d1315bc7c0e15972b6e157d415b154e3591154a6cbc151b38c414fb930c147ec2cf1473ec30140a689f13b0aed11396ebd41362a82512e72ec912ccbad412c9ce0512bedf7a1242639d121ebc4211d5603011d0d96d114d5de01131720e11288a8711274d231117c8da11062ea81100321e107a047d10627b1f101ac3c8100286bc0ff46ee00f9409e90f8ec4c40f4b7f560f47b66e0f03be700efd143c0eb087ef0e74cb170e6c4d7f0e3f7ce60de84f8b0ddc81220d8927fb0d7363490d70654f0d5d3f16
  | 6, 2 => 0x2282362722649c5e225f40f3225d1d582259f8b52238cace2231d88e222e3b5a220157de21523421211229e820fcc039209fa9bc20984da7204f402e2048ebd820471408203344021fc78c601faa53541f55ef661ede02431ed660191ea293401e56d8711e4a58f41e39e5c31e3308ee1e1adc021df611d51de52b521dbce7291d8f01b31d80c5ef1d76f43a1d6ec8141c61e0f01be6d6b51b9a70681b663ed11b2339731b2109c51b1033f01acf6e3b1ac370da1aab0e221a89bcee1a29af2119f0853419b2328319b10e99198994fc1986cd69196c27f21957cf77194a5938192c0f1b192ac7d91900e66918e378db18dd75ab18b0feac18a7da9e189c2528
  | 6, 3 => 0x2f98de0c2f3ee4242efcab8a2eee2da82ec611c52eb322642e3d8e742e090caf2d7e27602cbad3ca2c6f9da32bedc5d12becab232bdcee552bd7d6cd2b7df3782b5c24492b2b2b1b2ad870cc2aa5db6c2a67f8612a6414de2a4f32b02a33ddf92a32a8d029bafdef299acd0e29685c02294783792932c7ce2923be0428ba4afc2862dd1f28003a5427f9441e27add7e827a6819e275b920526f4be6426db24d9267960a9265a7bda2620acb92612ed4725f5b6ce25cf10ad25852ff625156c24251116c22508acba24ee421b24ce35aa24cddb2f248d6b562485ace5247d80bf241c72702402d8e523b88e862366f02a233cce4f230caaff230189d9229a7da0
  | 6, 4 => 0x3d88f9a13ccb2b353bb28d163b9f8ad53b6290ab3b068b1b3af777873ac9cdc23a3c85f83a3b55f83a328de33a0b82b03903c35c38fab25f38c5ab27383a77d13814eae73800e58537b13a9837a56d79379525d7377c4b013768982c374b95f93655a00e3607cbd435e951ba35cb243735a5ceb13591b1e6358bb0593576a9a53543c54d34bfe3a2349120233462e0c634466be9343f338f33fba86d33e9f78b33ac9caf339958133376233c335f0c173341409b33347131332c18923316cea833044dc93303068732fc7e7c32e8091832dbf56032cf1ca5329039f6326e740531b49417318b9d5431790bb53127429830f7aa12300c1d322fc6fa552fb84464
  | 6, 5 => 0x49e243a74955725d494973fc48e7ac8548abebed48a046e54881bf2a481e863947f2c8de47a65195473fe445472c82a946fa958046ca985f468652ba4619355e457a8313456b3530451a7cea45093a3d44ef819144b287a244a1c72b448e9c83443c538c43a66a4d437c654c434baaa94340e96a42e842e442cb427842c9b70f4275e18b4274edd6426a60974227481b42117de6418d3bb641441c354123f61740f838bc4090fe9340735eb5402d7fe43ffd5c943ff23b6e3fdd0eb23fbcc4993f98aa6b3f79a2673f5c2e273f0dabe53f06b5873e6bd0413e52fe2b3e1fecc83e12c7723df3477c3deaa9d73dd719173dc299f73dbbc99e3db1d30b3da05ddd
  | 6, 6 => 0x576e03bd57613dea573bb5be56afff03566ce36556452278561edfa955f2840455eb63f455cf9c6255970e1f54f291ea549f4eda5488f0e55487fbf35449b6325438f2e953dafad553b9ba095376e535535f914952e5a07952d0146a52b89880522ba087521d4049521c677651cb872e51992fab519642dc51551b2050e75588509d4e445097b9ad50968868504717cf5020bfba4ffeec8c4fefea444f8b47d34f6827314f4e42f44f2ff3c24f1469d34ec0e3b74e695ed14e4b60e54df533d04dcc17ce4db870a34d8cdcee4d533d8f4c3fd8204c1725d44c052c0c4c00ad6c4bc4983a4b7811394b5c0cb54b4034e24b1ce7dc4a73fbc74a4de9fd4a01cd12
  | 6, 7 => 0x643224c863a4b3e4637dd590637c60536349f5966348ae546341dc226306a65c62ec0c2962e2a04f6274b11c626b3a816209432661f9607261f41b5e61da81d361d91fd661cdfeb061731640614f457360c2e630600a545b5fe17d645f5805055f1c9e2a5f00427d5eb755875e79e9cf5e4570e45e41f3575e1856d95dc5d6335dc081505d8e50585d2f5db85d2d98545d013caf5cdaec6a5cd140445c5f338c5c2e3db65bf7671c5bbea9c95b9607635b4e9d285b49d8815b4671025b38c87f5a82452d5a3a5cbe59dca8c7599f7a0f5986e79859818db158f72b9d58f6254158edf83958cda01a58cacff858a4fd8f581a21555814241057c8fdb757c42dad
  | 6, 8 => 0x74c13f7174a751af73c232857312237a72cae388729461e87267581d726102e571de09bb7195063f717b8eb0717ac19d70f784ce70a8ef22705403e1700221d76fa0552f6f9508a46f2aaebf6f17fc5e6f0d190b6debb9316daed7776d9a62e16d3049b76cbcbcb06c886e976c20a5576bf36c046bdd90546b4dd7266b3fa2656b3c127a6a5094cd6a0d4c9969a6912569524f9c6938b5f66921b677691ba78769134e42687d845a683ffde9683af68c6813f85067ae2a06674053aa6733f57c671fbaab671f214d67187b3b66a6fbd3665d453e664a7a62661a281665ae6d5e657144ad6549f7e565333af364ac631b649587a26451a4cd64505d8b644d974c
  | 6, 9 => 0x7f43502f7f405c637eded34e7ebbb9217e906a7b7e74c6217e4b07a37e3af6ce7dd32a5e7da655b47da3b6e27d9630af7d8764d97d8080967d71caa57d56143e7d34b5237cb0de5c7ca540a67c43792f7c0e0e087bf795b67be36d2d7bdba9e47bd39cda7bcff81c7ba8071c7ba061757b9cc4ae7b62aada7b47b9167b40b9687b3424817ae8c66e7ad1e41d7ace681c7a95a78d7a779fdf7a56c64c7a3e41bf7a3503897a27523079f1ee4479b13327797864067944182d78e6aef278c60afa780b112a77c7273677c128ff77998b657769df2d775b719a7747f7dd76f752dd76e4f92376dd444576a2dd06763e2b97761cdd9b74f3f97f74e9027774e8dd0b
  | 6, 10 => 0x8a28818c8a16b9ce89e4bdc989c2fdfc8989ed48896d47528938c81c891c16ec890fb8be88f490ca88ce41e988ae94ee88a3642e88953dac8874d7d588263da487f4dc3987b045cb87a569c58795e0fc87855bc8875d8dfa87209b3186f038fa8694fb5e85dcaf4e85afe74285af67a985970d36855998d2854eac1885221e6d851c62228513ded38501bbc684bd9508846bfb5f84484f3d8446fdc3843895f4841cca9e83ca7a3e83be6f8283ba4f4983b30f0e838ec764834ed982832e4de48304635a82f225d88299853f82992c2181e3df6c81ddbffe81dc1b1481c67d7c815448028118925880e6238e807cc53c7ffc82727ff5d2417fb78c077f77153e
  | 6, 11 => 0x9581cd34957b5cc6955fd7d69511974f94e3193a94ba19ce94b043de941a566e9419aea493f3359c93e350a293d1038793ca2cf29318be5592cff44e92a907d29265bb10924822c491b1a2c49170cbe6915dcac091310605912a41c390f8b79390e8dc4d90dbb6c4908910b8903bfae08ff017148feff8bc8f96905d8f51b47a8f33020e8f1475508ee932258edd14538ecab2c08eaec0838e987ff28e66309f8e4a84d48e4705ed8e11b60d8dfc68998d8bf1178d622b388ce62cda8cc732268c9bf42c8c988ca58c93c8068c5d7dc38c577a938c26b7b38c0fe9f28bcc4db38b8de4ab8b68befd8b396a198b30229c8b2507238ad5862f8ac53f3f8a4b665f
  | 6, 12 => 0xa2011560a1f04eb4a1a95beba173404aa11ce06fa1198510a10e7a12a0ed38fca092f5a0a0899aaba07fcad6a04f8e29a03f8b179f9e76dc9f9a07cf9f8e79029f62151a9f4fcb259f3501339efc8a8d9e611cfd9e2fce4a9e18071c9de49d719de1fd499d83ca5e9d6da5cd9d3cd3939d3c1a939d0e682e9d07c9359ca83d9c9c6a14a19c4138ae9bffb75d9bcdb1869bbdaff39bbda4999b7349069b2ba8639b28edda9b19945e9a64879f99cadb5e9998657e998a7148997e1e7b9973385898cf80bb98c44e6f986194e098535c6f9807703e979bc9e8979a14f1975e9086973d0dbb96aa6da79690a28496534ff195d3fd9d95a84042959a0d6f958954a2
  | 6, 13 => 0xad90d033ad645a9bad41b82fad40f3b4ad29a70aacd3d68dacc830deac8920fcac78bb50ac6e9034abf2ec2cab89a6aeab7bd72dab4483d1aa94659eaa8c0ea7aa6bd388aa50b8bba9ef4ad3a9d8fc9da9d29fb7a9c359c0a9a6ff84a989727fa93194d0a914aa47a8bcff48a899f8f4a8558d62a847b97da82f90dfa827e40da8273832a7147779a67d1a07a66d9104a65e83d0a65948dca65829f9a655fa48a626eb7ca5e399eca5c26085a5c1ad00a5a1d0cea54eec3ea529ba15a5252e00a5222040a4b5ba86a4a14780a4751f1ca3a4ce13a3954510a3890c42a3445205a332494ca2709f23a2643314a260e8a4a256e95fa2281719a219dcb6a21041c5
  | 6, 14 => 0xb8729aa7b82f1333b80280cbb7c1a353b79cc884b78c3a0cb77b1387b75e6be4b72e1988b71a3c2cb703e15eb6f23c37b6a113c0b66ed010b6603004b63bd62eb5cee40bb5c6a763b5b18193b5a3fa67b5890c2cb55a25c5b4f821d3b4c0f497b4bb3ea7b441f038b433ca6db42b956ab3817822b370a42cb36ff215b312af53b2ff5bc1b2e8d8d5b298e85fb297ea32b265e95cb1e2f2b3b1a0f573b19ac752b1987754b18ea7d2b186f8e2b15e3a25b15633e6b1357f7db12d77bcb0ca9909b0a1ea2ab096beedb092519eb06e9943b068aecfb03d6d1eafa82493af985ea7af6f04c8af216591aee68b62aec02b60ae809003ae65ea58ae062aa0add6ce35
  | 6, 15 => 0xc6913c8ec650e25ec60f1c2fc5fbda2dc5d7cb65c5bcadd1c523656ec5127b93c451234ac3d663dcc39f4cb6c3387036c2ad7fc0c2953df6c22e1b2dc21ff82bc1f2a3d0c1dcf752c1a4ab1cc1a159ecc0dc0c48c084b742c035039abfb9dd08bf9ff725bf8e3a7cbf72402fbf124768bef0119fbedfabf3bed2fa35bed2c807bebdcc7cbe8400debe15a683be027eb2bdf23c03bdaad0dbbd4e8ee5bd2750a1bcfc6962bcc7ab31bcb9a22dbc48b084bbe99ff6bb5a982ebb3b77e0bb31b9d6bb2a32bebacef56fbacc42f9baa011b1ba7642f1ba3a6d03ba346190ba31ae6cba08dfbab9df7134b9921621b95c6a06b93a53c8b9387bf8b8a84727b8a03c6c
  | 6, 16 => 0xd350e199d3024829d2cd6514d2ab4c1ed28017dfd266dc14d24a5c85d1f1de1dd1c95923d198d191d184007fd13c45a3d1322fe7d114979bd10dc431d0fb6d0dd0df5a23d0a79d3cd058a534d053618bcf52d6d7ced06081ce839da7ce63f9afce59b1fcce401871cd678384cd596064cd579a6fcd309b7fcd0f3027ccec3d11ccb67022cc7a8ae3cc713085cc7028e0cb94263dcb8dc23ecb62548bcb5fdbf5cb472171cb441219cb3e53c3cb08d14fcaf7786bcab0f86bca98c28aca791623ca70a4efca62abceca4b65bdca237cbfc998e491c9111307c8df90dcc8abe78ac7ead8bfc7a0ca2fc790e67bc77120e8c73ce645c7296f3ec6c15110c6a03533
  | 6, 17 => 0xde757a1fddee2986dd7bc185dcefdbbfdccdfb91dc8cba4ddc520633dc008c2edb8dfd38db8b5d89db79418ddb71c4fcdb382d48db19b920daf33047da7de461da5f9a44da1100d4d9e03df4d9afbb96d976a974d96f9af5d92d2357d8f82d31d8c3e945d8ba8973d8a0f599d8978edad8752833d84a9352d8415a78d83c308dd81ae453d7f6ebb5d7a5986dd7533556d726cd93d6e4d8ecd6d3e515d679be41d66796add64e00e6d62b055dd6292d8dd628e6c0d60998b1d5da941dd5bf42e6d59e56b2d59a2dd1d572b25ad55ef006d51fc4c8d501ec72d4ee0356d4e6cc8ad4d17f34d4b8799ed44e819fd38e3dc5d389438ed37cb8b5d375eec6d375b4f2
  | 6, 18 => 0xe91e21ece8e49188e8e16311e863b795e8508d8ae84903cbe83b4459e829bc25e7d9a2fde7c6ce44e7b63a7be792edece74c990fe7386fd7e72d5d70e7226f19e70d7d06e6e6e5cae6e29df4e6c62417e6b6a718e64a994be61ea7a8e616c9c5e5cb5874e5b16829e5729251e5498edee52af8a7e5130935e4e2e5e5e4d7c4bfe49d4e8ee4229bdce41a8ecee3e629a9e3a33646e39955eee36563b7e34afbfae339482de326952ce2e234eae2db15eee27142eae234466ce22d262ae210c6dce1d3dcafe1d334e5e17c7701e16cedfee11467c9e0caea52e0beee01e072b006e03fb521dfd7ce5edfd487fadf8bb173df2a5227df299cfedf193160dee6646f
  | 6, 19 => 0xf4576061f437d8f2f415dc69f40f8089f39f081ef37be6c6f36d4f2ff31a2f9ff2c58159f2b0e559f2659ff8f25acdc1f22ea55df229634cf2199926f2033e58f1b2c03bf1927571f18405e0f0f4ffa0f0720676f066a05bf0353273f00b2380eff99ceeefd913d2efba9ba1ef689b67ef57bc76ef420badef3dc734ef3b0e1aef3523a6eec80053ee486d04ee23a80aedf709cbedd8b59fedd4c620ed535ab4ed2150faed00c7deecf316a6ec9ce3f4ec97d44eec904f73ec8faf72ec2afce6ebf4e451ebd18d5deba803bceb4a3d1beb214fbfeb1f5cf7eb13904deb03451deace5837ea87aaccea4a6865ea214d14e9ed97c2e97ffb95e97ff1a2e93aa251
  | 6, 20 => 0xfdfde2c1fde1b866fd210748fccef389fca4f3f1fc95c8ddfc7398a8fc3b5d86fc3a1644fb2c1a6efb0dce5afaec7866fae6c0a4facbc73dfab01b72fa9f541ffa679995fa3cc41afa1d1dbaf9f6a795f9ed0938f9bd7ce9f9b644cff90141f2f8fe0a12f8d3b464f86fabf9f8675426f85faf1df84e026af84debdff8351437f828deddf804f0cff803a98df7fd2182f7f37b49f7c102abf779e6a2f751c9baf74fb3fcf74e84a7f72fac55f6fd0774f6f90161f6dd4e7bf6943ce0f6768589f6445815f6133109f5a67af9f5a360b9f5a0b63ef59d96dbf5876329f55cc843f548701df53fd4c1f52ebca3f52ca4dbf52b5d99f524d58ef508faccf473c11e
  | 6, 21 => 0xffdfa9f1ff50dea0fef62520fec3e67afe86adc6fe7ad50afe7464c8fe6d8938fe69166cfe47272bfe046662
  | 7, 0 => 0x9e3ba1b09c80e50099cb74d099a7b4409607aa1094a91aa08c98cc608b794fb089ef0bf0858cb6a0835910107e4a9c907cf1f6707917b04074e33b207423ad5071ebcc6070b6e2706a471e506465de5063a8b9e0614be9f0609d93005eae67805deb16905dba0bf05b329cf05b2eac505a7c763053be41f0535e85f0532d237052c633304ead0ce04e90f2c04e3ea020479dfb404721a46046a52d90462e135045bc8ef044904a9042a2dfb0420edaa03fcd6e203f5a31803a9625c039a82b7034aa84a0342ee7a0330158a032dcf4702b1aac402a36d9d028e48480235e70102253f140212a70a021284da00fc658000f5f67c0091daa400284ad20012918d
  | 7, 1 => 0x156d0cb515653d681559eb5514b11a891473db8213fda56313e81e5613b98fff138b29e3135b2fff135a76ff133bd655133a34ef12f53f0412ed65f812dc1a0212c20066129e49aa125588a01227f72312238fbb11ffda5911848b1511514c77112ed0b1112ec5f510ab6a7510886d161082e40b101cf3100fcc143d0f998de60f7412130f47b66e0f4449ac0f342ea80f08714d0ea5ad4b0e9b4d760e86cb510e5684bd0e499dbe0e3c2cda0df47cab0cfdf2310cd48c5c0c9e3f430c3ee54d0c3025590c0600430bcd61570b70e1e80b1419d90b0ddcf50b0d46330afaed940ae4e73e0abd41fb0a75aa570a5146f40a3643350a0eeb570a0aa76c0a02e995
  | 7, 2 => 0x21914e6a218a64562185dc372164fee02156469b213b91cb2133656e2118d8ca20814bc4202f59a9202b40b21fde30151fcadddc1fc587ca1f2a40481edc361d1ec8714f1eb1f0a11e83ac2c1e38c3611e240a131df5c4f81df400891de93ccb1dbff0491daf8ff81d1ff9bc1cb356241c970e8c1c6686f61c5a69c31c4adf0d1bbab6d61bb355321b7ca0f41b59c8011a81704b1a370f6f19d6e25419bfab7f19729319196939d2195f86c519324a89190eaf2f18f5ed8f18e316c618e03e2118b147f318a3befd189eabce1862384b17c3cde0179e164b17919cb6175cc03e172babbb1714a0de1702826616d5f15716c4ecbb1696f00a161b607615ebf2fa
  | 7, 3 => 0x2e1671db2e143c642dde0e0c2dd5e4112db8ca292da924992d8a2b0a2d4ca52a2d0b08af2ce519742cb458b02c54c7862ba9181b2b763e862b1126e02aa3544e2a71ab6e2a6bb0532a4e745f2a3349942a11c83c2a003bd329bfe79b295e95d32955d397292d555f28c5433128c3a7c3287632fc286f84522830cf20280ef3e627e89eff27b11bd227183f2d26c65b7f26c330b526ada6e0266ce7972611ef1a25fd7cc625c5372925b7f02025897ae425492096251f66e024c03f5024af1e4c24a77ca424a4de9024a433352494566b246a0b8a2424837a2414ac9723b0b50723949ba32372b9f22366cc6622d1e20022b12ef022471aec222383cc21d6d258
  | 7, 4 => 0x396fe2233936b2b9393591f539027ef638de45a838b1b49938acdaf9387cf53238727b7f386dc6753829b24937f723b837cf64fc37ca2b83378ac532377e2b5d374100aa3722316636f8386a36b2751e3663604b3622fc1e3613c518360d776e35d968a535bcd943359553413570fd1835389f9735088483350161a034cc7b8334b7dd4434a5df6934824e4b3398f845338b1457333fecef330a93f332e33874328291a33276ea7c3217679231fe05c63175512830fb29e030c0ac5130ae30053092718e309181623081708d30375ee6303247ff302c87ea2ff39f242fe076b72fc1b40a2fa75c792f3d7c162f15f2d72f0b04fa2e73ac012e3e0f752e1f778a
  | 7, 5 => 0x45bd00e64566e4914553c50145166e0d4516096f44e3171544b53eb544ac34cf448e9c8344637b7c445bc38043ff470e43f299ad43b434ec4366279842f9159c42b50acd4292c41e4234b33241dcf2c141cae485418508004106038a41055e2c4101164340d19f5740a1669c4090fe93407e9ace3ff162513fea2dc83fd339723f99f4743f91c0c63f74bb453f6a97793efbbcfe3ed70dae3e1e12d33e12c7723e098a5f3d9d81a73d967a183d71fd593cf82e543c8ba8af3c7bdb083c5d338d3c5995c43c482e173c1ed1c23c1c51473bfbc27a3bf553763bb498143aefc9ab3aea12e13aa0418d3a99cd023a7a6f103a6372fa3a3b55f83a046aa139965848
  | 7, 6 => 0x52267abf52084b2c51d54e5151a88ed951750ba65102dbdc50f865de50f2957050e99bcb506e832d5047ce894ffb3acc4fcc0b1b4fb41f8c4f6674a34f23cdd54ee851ed4eb232304e9faf814e5a8cf94e393e2c4d8bf2394c3bfec74c2e2dab4c2526b84bc4983a4b9c124d4b59e9114b43e8b94b3060ba4b0721694b053a144aac3dc34a4de9fd4a07ce4749d371a349b921ee49b261b149a58b5a49a50a454994dbb94910e1cf48f220d548ebab6c48c10a354899c9b048954cda486b9cc5481bdd5b4819470e4807b8db47eeba0147edb25c4783ddaa472aea9146f6bd9d46e757da46da15bd467e11b74646852c45f94b6d45f3d85945d1619045c4616d
  | 7, 7 => 0x5d6f4c635d068fe35cfa007d5cea777a5ca778a05c8ed3945c8704475c7c04cf5c4051925c3ace115bae02ec5b7034a45b5486745af33ad65aef23a75a79a54a5a6db1f159d8d2e559b77461599d2367594545ac58c7185158c393c658a549a958a4fd8f588647da586d653b5852a2d858119e98581087b957e5e13d57b0cc4c57a0789d579565fd578a7e97574a3c075739c7ed56f51c3656d3c25556b4c1b156711b3c565e118d562ee5515626438a55eb47d2558acbc455440dc2550d954954c0169154c010f65478803b54617bf95431b23f53f6003c53dc75bd53b9ba0953b861bf539837aa538a83ae52afc25752a4570f52856c84523ec097522f6d7b
  | 7, 8 => 0x6722c01366eb36e166c0728d66ae51336699c462669919026673c3b066704cbc6658320f664606fd661f5262661bbe8c65dc5d0165d89d5165c7f1e1655c4e5a652bc5bd65160d1964f86a7063e1411163a5592a6360cb4262ec535c62e1216e62d8cb5d62b51302628c736e6242053b61fc111a61f71a1261ded86661a87c9561959ca0616c44916158d64e614251e6610ef60f60fba71a6088d7de60808b51605415f6601ec3da601407685fe958b35fe017c55fcd68955fb9609a5fb0237e5fae7b465f4dc09b5f16df6a5f1383455f0f6f2c5ea41ea85e7bfcba5e6399fe5e4644e35e01afb45dfc82eb5df32cf65de69a595dd010335dc76f9b5dc250ec
  | 7, 9 => 0x700bae0e70065eca6ff0d9016fb5626e6fa224ac6f43ea976ef970426e9fdaee6e9f0d0f6e9b7d9f6e98553f6e8e3d2d6e09f0ed6d9722a26d8d14aa6d70ac7d6d60d6bf6d42aa7a6d3049b76ce2ddcd6cca26066c9140786c90fd2d6c78282b6c72d6526c6b07056c66891b6c42b8326c383a706c1e65046bbc1cf26ba2e3c56b80cd876b7ef5b76b77266a6b3dc66a6b38251d6ad97ffd6ac103f16aaeeebc6a80edbd6a758cf26a648d686a6356dd6a0e41c86a081d1269c43a7369524f9c693e3acd68e057d568a6a9c3689eda7668832f49683aa43768349a4e6822486e68155dca67dd5bb267d6a2c867a89e0f679a9a7567611c1c675e66dd6742a7d3
  | 7, 10 => 0x7b2108ee7b1858667af261497adeaeee7adbcb397a831aff7a810ceb7a8096417a7fc5a97a5716df79e743ee79abc87179836004796641d97956335e792ecc9778d0df787893ff42788c2ff5786b96e1780206cc77dbdffd777373937772dcd17759b222769bd9d3767020b6766299e77660a031765f42f5761cdd9b75b1012475923e317582c11274a86c37749b279f7480d247747f6528746f8f6a743c0a8174391d8f73e5a4f873ccaf6873cb755b73b1119373921489738bcf277357c99473033dad727d88577238611e7218c06d71d3a02871c312f171b8b9ee7162bd45713cd90c711b87ca70d1106770cd5ae470c1f597708a57377048f871703922b3
  | 7, 11 => 0x86355d738618a37a85cfbd4d85bc2eb18583b1c485695839854f651884cdc56e84b1beab8490d644846eb8568469e18484310318841371a88409ecbd83c05fee83b341868394a9d48391425983461925832a835982ee16fb82b59be682a2a964829a5eec8285a5d88277192482476245821c9d5a81f0dfff817185458111636880f5fc99803070bd80245b577fb49baf7f9e142e7f8b9f887f77153e7f5e3d1d7f5ad5a27f4b0fa57f1e13587f18940b7ef65d347e62cc177e62c7897dffcae67dec58af7dea21b37dded1907dd43bfd7da655b47d945c937d5e01fc7d2f62d37d0b4e037d00d2c87cbf8fe27c8756477c85f1297c8289ae7ba9e04a7ba06175
  | 7, 12 => 0x90962ebf906a716490646ba79007b8408ff3586c8f5565b78f1475508f0596a88edfb5628ed8dd848eb6e2ca8eaed1808e9288ef8e91d6ee8e46ca478e0c09808dff31bb8dca957e8db83ebb8da3b4098d9225708d7ea7078d52e9ac8d3e1d918ccae75c8cc45e208cb5433f8ca614038c577a938bd6858c8baa2aad8ba2ee7b8b33bd8c8b0e79318aa94f158a7a9db88a452ef08a3ba25a8a224c288a105d9089fb74e689ec122c89e9d6fb89cccd3289af8da288ef6b0288cc1d9488b6d63c88947aa58856635b8833f55187e29fff87b92c1987b8204387a85dfc87a6116287846d878778f3be8738119c8704a19986d42db28676d477864345b3863c78f2
  | 7, 13 => 0x9a67f3379a3b7aaf9a201cbc9a20146899f1845d99d967ab99c9a77399c7e27099b7a33f99709f4d995790b79904fb0b98c6cc9598bec05598b9ce0b98b0bfec981d3ae3981278089811ba8397e4107297c4975d9791bdef9747c8749736337096e8157a96e3c84d96b972749694eff2965c958995c31af895abdd7695a7389d95933abc956d0eeb951eb3b894b9de2a9493f2d894905fde9419aea493c2f0c093b65796934ff48a92e53e3792ddd80692baeec892b99b9592acd3a99277c3599270e19092646ea3925becf9923924e79221c0b191e1923691b813ea91b41eab91aeb734919e268291710276917016bd916c1ade911fadd990facad790ca31ab
  | 7, 14 => 0xa46d4e4fa4626ff5a427599ba3cadf5ba35dcf08a33be304a333f748a332494ca3285326a31fcd98a317fe4ba3091c40a2d3ea1fa2cb5c4aa2c33024a276b7d0a24016ada22d274ca227a957a19e3635a19076c3a1827db4a135799ca100c39da0c6aa12a05ae948a01f2f5e9fe5ac439fd991b49fc81bf19fa8567c9f803b669f67cab99f2bf38e9ee191949eddfd0c9edc811a9e68ddc59e672afb9e5e506c9e56811f9e28096e9e0214fd9debb0569da9a9399d2cc9799d13c6a39cd157399cce248b9ca75a479c73ed129c5935c29c3c10989c14133a9c0945a09beeedbd9bc675549ba8ca2e9ba312b49b9703f59b27dcd09afd8f8d9af586d79a850e28
  | 7, 15 => 0xaf678107af5eac3aaf552038af3327ccaf0603d3aedc9593aed8e7ccaeb1faadae81d745ae809003ae7a07f8ae49084eae3592bcadac92cbad79fb17ad5c62cbad5b22f9ad4fc582ad09eef0acf69531ac4bb155ac2a5629abec8067abbb8f22ab387fadaae5c275aabb0592aab59f25aaaa7dffaa82d705aa439b41a9ce7a41a99cd265a947f467a93b2527a9375109a8ef89a3a8e171a6a8cd2faea894e215a862bd1da8615918a82bb8c1a7e9d052a78d32dea76b4f4da73abbe9a73ab329a7271011a726a197a6d49e51a6c90998a683dfdba67e52b1a6768364a655fa48a6365dcfa5ef34eaa5e581dda5c26085a5ae4bb6a54714f0a5275c0ca4a14780
  | 7, 16 => 0xba9c640eba971d82ba5a329cba4894cfb9f6f76eb9d60c18b9d087a7b975a333b94ef207b9238bb6b8b9d042b893c449b884651bb8750d6ab86874fdb82ebfcdb7beecdcb7bed18eb793cbc6b7794bf6b76b5ca7b74adae2b711d461b6fdd1c8b6b0cc98b66d64e5b6679c5db66361b7b657f013b5e1844eb5ac1927b5902909b58df277b566e59fb5428508b52bb7ccb4826f84b4814cd8b40181b5b3fa7eaeb3d1d119b3c9c30bb38c16cbb34d471eb34bd9ffb312af53b27d87b3b272d08db26a3914b236f82eb20837f8b1995efdb1918fb0b1678ff8b148adb3b13c9edfb1215442b101f2b3b0c14ec9b08e7f29b0860dffaffa437cafbbda67af7fb897
  | 7, 17 => 0xc5133493c51047c4c50fba8ac4f3c18dc4653601c45e3e13c45b15b3c41bd9efc417532cc3fa5a29c3cc2dc0c3c03851c3afd2a5c393d79fc3404222c2b5a56dc2a56e5cc2613d87c242d45bc23ae89fc232b877c1c565cdc1915a0ec172c3d7c1438dfbc132758bc0e46e0dc0de16d9c0bd54d6c0bcc3eec0324461bfc1787dbfb9dd08bfa3b8d5bf66a834bee9f73abee4b902bed78427becd8a39beb90e1abeb27d62beb104f9beab9042be7b7bd8be42d1bbbe3ae4efbde508e2bd85e65fbd341396bd1ab141bd1857eabcf03cf9bcc92f26bcbad1d2bc878051bc60d16abc1ca523bbfbd7aabbd43dd2bbcd479fbb475f2cbb3a4e15bb018637bac02397
  | 7, 18 => 0xd2c7c583d2098388d1c6eaa5d19c6925d176bfb4d16ca0bed130e37ad10eeb0ed1085540d1066093d0f86a60d09297b6d00de939cfc73faecfb93b24cf95ef5acf36e63bced3dfd9ced1b316ce9d354ace361821ce317d5acdb04a42cd9de1f5cd56adafcd3ae17acd359d45cd197cd1ccf29522cc5e9a47cc1411e4cc06253ecb71db68cb6cf6becb69ce5ecb4f5e73cab3ccd5caa8f2f0c9e6e84dc9d81675c9a339fdc9791836c949a14ac90b667ac8c8794ec895517ac861da35c85246a6c8122111c7db80e1c7c3bb1ac794af50c77fa827c7368a07c73361a7c722d832c71fc81ac6df3be8c6d99631c6ba65efc6afa9adc6af14d6c68d83fac5c7c6c5
  | 7, 19 => 0xde83b7ecde1e508cde165839ddf86865ddc853e3dd82a33bdd7e60f6dd71a4dadd580b4fdd32f182dc993ba3dc95ac6fdc797160dc580c1cdc2c4ec1dbff3966dbebff0fdbd7e2b5dbc58fc1dbb4a91fdb9b557cdb96031edb8dfd38db73afb5db08856fda910cc1da6f878bda3fbdddda24c52bd9e0ee8ed9666d41d95402cdd8ed43cdd8ab21d0d825c4b2d813239dd7f5b952d7dd9946d7cba9b5d7bbce97d707e308d6cc26a4d6c3fa7ed6852e1bd65e32c6d5fe0fffd5f4e3d1d5aa7164d583480ed55324bed5480398d53d1000d51f7162d4847d5bd474b519d470aa0dd466f399d444ecb2d3ce1aded3b4ff11d3ace227d36d52f2d30500dbd2dec766
  | 7, 20 => 0xeba789a0eb222eefea9c0e9dea49c39cea3d9d77e95e1494e90a9e26e8eb87c7e8735cf8e869473ce85a7ff3e834cda7e80761dfe77177a8e75621b1e749080ce717492ce6e4ee01e6c3bcd6e66a462de665a1e6e64e9498e64d12cee63e8d6de61c5f1fe5f3166ee5eae77de5bab4fce59d96b3e59b1104e54da510e542f83be4c791c3e4a2f4a3e3fb0dd6e3c02791e38d55f2e31c2994e3156161e30df211e2f6cea5e2c4d993e2c0314fe2b96760e25296f1e23a18e3e1e80fc0e1c39079e17bfdaae16fddd7e16729fce10cd1bde0b0c46fe0a773f2e074de69e016a831dfafae44df85cadedf57953cdeeaa3e3ded7855adeb61762de90a8c9de8ede08
  | 7, 21 => 0xf642186cf61f6178f606d993f5faaeabf5967a7cf5922468f573da4bf55501a0f52fd0f7f52ebca3f52540dbf4f4422af488d54ef467878cf43e1f1cf3dbc5eff383c215f367d1f7f33eb27bf2b9d874f2abe031f2a8dc51f21bf636f20babb5f1fe0360f1dcd0fff1b4fbb6f1af66a1f170600af165d328f14d2f46f1232c5af1175549f0faafcef0ebcf8df0d7b66ff0ccf46df09b91cef07522b8f0666687f041e202effa4072efbd2c4eef335fc1eedcafc2eeb4623aee989002ee8d2aceee803053eddbee4ded365528ed27dc13ece046c1eca9c9afec96075bec80b68aec43bf92ec3903c7ec306a44ec2b1493ec20b13cec089689ebd032e7ebc3d3bb
  | 7, 22 => 0xfe24198cfe1daa88fe19b549fe0321fcfdfd3b6cfdcbce57fda28674fd90beb6fd7bd7f4fd0404b6fd03f230fcecae0dfcbedbcdfc961bd4fc926e0dfc90b708fc8bca0cfc89bda6fc485e58fc4846d1fc28594efc00886dfbfba3a5fbf8db70fbdaa587fbbcb1d0fbb39904fba0428cfb8746a9fb2ad608fb14681efad792e2fa5d4e62fa3ddd05fa39429dfa11d0d1fa10fd1dfa0187f4f9d8abb5f9c8911ff9a3b42ff964d1c6f9611aa0f9208f7cf911121ef8d39dbaf83c1c2af7e23b98f7d411bdf7c102abf783f1a5f7751f32f760f6a9f75e5694f7568747f7153a95f70ee5b3f6fb34a4f6f03851f6da13f8f6c8de6af6a26468f68f2ba7f660409d
  | 7, 23 => 0xffda8dd9ffb58b28ffaa18f5ff641600ff4ad4d5ff3d1588feca471ffeca0541fe9ebb85fe88f2a9fe6faf54
  | 8, 0 => 0x28a5bcb427c93ad12781934226dddbc726c74c0626c5dee726b60929268e2ccc2547379b249d63ef241a19e7225227cd2238b79e2205790021fbdc2d21f40ce0213fea012085ba6f1eb180c41dbda0291d3ebfa81d291e511c1a73291ae554351a52295d1a51558f1a442660196939d21917953714c25be714445611134220d9133606d912fd05a5126ac74e11b6e00f10ea9867108cbea2108a262d10482973100de95a0f407a3c0ecd7e060e9187990e62c7b30de1f81f0db6ae630d359d660d31a8270b8bbf6b0a9f6c030a2c5afc09d69a7109213d8508bba70d07540f080626d8910499b2c1046cf47e03e5727601c0cf2f00f8abef00ccee94002f4827
  | 8, 1 => 0x4b36c4a04b0d465449d837ae48a30f484716cec646e757da452bb7f644aae8624488eff643cfd02243a4cbbe4341449642de074342b0eb2341e4c453414c634940b9cff8408d44063ff1a89f3fd89f2f3f99636b3f11611b3e22f7d83d41059b3cc117773c8ae61d3bcc4b8e3b8c25f93a9cdd1a3a2919be3889bf72386dc6753860df7e382614fb380b1a5e3795ded736209e1535db239335d7bc18352b3a5934bd92e3343759be33dbc03533c0c90033ac49493357dd27333c76583263f9b8315f0dca30a94148307f0a6530797d6f3069bd2d304644a52fdad6522f75dc922f474c872df05a092d7c3bfb2d6782ad2cc710002c9d909e2ad2a9b429ac8396
  | 8, 2 => 0x868b6671868acfaf85b3ccb18513d73f83b31a7d8130b34b8077f7197db3707d7db0481d7b901b097a98c0657a51c30479200ff0780e4084773a3b4c759045d87584e273752fd481745985b3740bdf8c73e927a17278be20711403f870e422b06f7a8d556f36b6b86f014b916ee55b736e04382c6d7b8cdc6d6ed5cb6bbf6b7e6b3d020a6a75398c69da458568b3dea4679e3ab86716b47363e033f763d8096f60c081b75f938c875db7a25f5be34c245a723280596d1b5658bcfd23563a36375619d07f55da7180555e780a5514da2a53ebb6ee5390ad1951726d4d509cfade4fc5f4ae4e828a574de98c734d2e4be94cae6cf64c50a0f34c1021324bba9700
  | 8, 3 => 0xb399a266b275c1e6b1914e94b1838f47b1107f00b0b62913aff87daeaf1d0a4eadf473f8ad1f9a1cac2bb981ac0f0adeaba7945fab7128a0aaea7c7eaabb0592aa70fe3da9bb98f1a99d0106a9536d8da90f5829a888922ba831e22ca7787976a68498dba558841ea4ef5610a4c9dd97a3fb7575a3d3d878a3ac4ce7a240ba31a1232981a0c6aa129ef0436e9df24a1a9d3b975e9ce2885c9bed4a3797e41072979476b8977c745d960bbbd995546bd0950b53529492ddb292a9353792427637919e0efb902d5b0c8f95124e8ea1b5b78e72c8808d0214918cac4f718b9a7c8c8af19b8f8ac1d32889941c668969c3558899f1fd878389bf87052ecb86bb2776
  | 8, 4 => 0xea15debbe9877a69e8a9e5dbe72b167be6fe5703e3cc9162e183f5d5dfcb65f5df0b1436defad26fde2570bcddef91dadce9ce0ddb9c4d56db2c04c2dabcacbbd963f390d7cf11d9d6dad02ad676da41d65b2656d5f72ec6d35f5289d2c7c583d271ba71cff609b7cf7791e2ce904c00cd52d7cdcb78c448ca5896e9c9d81675c972257ac7fd48dcc7abb727c638f60bc629c73fc58557c3c5825014c52293c1c3753fb4c1ad5ec7c18ac36bc14eeb0cc060a091c02126d4c016ba9bbfa320febe769f18bd4946fdbc0e880fbb67b744bb553d6fb9fc0058b9653685b940c30cb7f96484b7794bf6b772dcf2b750509fb5e0fc76b535655eb4800872b41a71fa
  | 8, 5 => 0xff123350fe6ba077fdf4a2a0fddc089cfd8a6278fd76da79fc4e4806fbadfa39fb32252bfadbc699fab21684fa4e329af8037aa5f7af6be0f2c5148df28c5bebf24622c7f1dccc71ef2e9b0fee9b0dd6ee9a4055edfb11d3ed36436aece046c1ec9f0221ec4ae460eb7c0bb4eac36ef1
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430b749d50ab40748eeb3136853b158ad0fb03b1c5fa4234630a0e1879577cbd18262a89ff75d017f515a785beb46d9577144efaef63ef2c9303d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ff00ff00ff00ff00f0f0f0ffa0a0a0ffccccccccccccccccffff0000ffff0000ff00ff0000ff00fff0f0f0f0f0f0f0f0cc88cc8888cc88cc
  | 0, 1 => 0xf0f0f0f4f4f4f4fffff000000000000aaaaaaaaaaaaaaaa33333333333333330f0f0f0f5f5f5f5fffffffffccccccccf0f0f0f0a0a0a0a0cccccccccc00cc00
  | 0, 2 => 0x88cc88cc88cc88cc00ff00ff00ff00ffcc33cc33cc33cc33aabbaabbaabbaabb0000ffff0000aaaaff00ff00aa55aa55f0f0f0f0b0b0b0b000000000ffffffff
  | 0, 3 => 0xff00ff00bb00bb00f0f0f0f0a0ffa0fff0f0f0fff0f0f0ffcccccccc00000000ffff0000ffff3333cccccccc333333330000ffff0000ffffffffcccc00000000
  | 0, 4 => 0xffff0000ffff111100ff00ff44ff44ffffff0000ffff0505ffff0000eeee00000f0f0f0f4e4e4e4effffffffbb00bb00aaaaaaaabbbbbbbbffffffffaaaaaaaa
  | 0, 5 => 0xffffffff00003333c3c3c3c3c3c3c3c3ffffcc00cc00cc00ffccffccffccffccffff000055555555f0f0f0f0f5f5f5f50f0f0f0f0f0f0f0fffaaffaaaaffaaff
  | 0, 6 => 0xf0f0c0c5f5f4c4cffff0000fafa0000ffffcc00aaaa8800ffff0000bbbb0000000033ff555577ff0000ffff0000ffaaffffc0c0aaaa8080eeeeeeeebbbbbbbb
  | 0, 7 => 0xf0f0f0f0a0f5a0f5f0f0f0f0b1b1b1b10000ffff0000fafaffffffff333333330f0f0f0f4c4c4c4cffff0000ffff00fff0f0c0fff0f0c0ffffff0000ffff5555
  | 0, 8 => 0xffff0000ffaa0000ffffc0c0c0c0c0c000000000cccccccc0f0f0f000f0f0f00f0f0f0f0f0fff0fff0f0f0f00f0f0f0fffff0000aaaa0000f0f0f0f0b3b3b3b3
  | 0, 9 => 0xf0f0f3f3a0a0b3b3f0f0f0f0a5a5a5a50000ffff0000eeeeffffccccffffcccccccccc00cccccc00ffffffff88cc88ccfafafafaafafafafffff0000ffff0f0f
  | 0, 10 => 0xffff0000550055000033003300330033f0f0f0f0f3f3f3f3ffffffffff00ff00ffccffcc000000003333333366666666000033ff33ff33fff0f0f3f3a0a0a2a2
  | 0, 11 => 0xff00ffababababababababffff0000ffff4444ff00ff00aa00aa00ffffff00aaaaaa00f0f0c0c0f0f0c0c0cccccccc99999999f0f0c0c0a0a08080
  | 0, 12 => 0xffff000044444444f0f0f0ffa0a0a0aaaaaaaaaaaaffaafff0f0f0f0c0c0c0c0ffff0000ffff0055aaaaaaaaafafafafff00ff00ff44ff44f0f0f0f0a0a0b0b0
  | 0, 13 => 0xbbaabbaabbaabbaaffff0000ff000000aaaaaaffaaaaaaffffffff00ffffff00ff00cc00ff00cc00fffff0f0fffff0f00000000055555555bbbbbbbbbbbbbbbb
  | 0, 14 => 0xaaff88ccaaff88ccffffffffffeeffeeffff0000ffffc0c000000000550055000f0f0f0f0a0a0a0afff0fff0fff0fff0f000f000f000f000ffccffccaa88aa88
  | 0, 15 => 0xffffffffcc00cc00f0f0f0f0f000f000fcfcfcfcfcfcfcfcfcfcfcfca8a8a8a8c0c0c0c0c0c0c0c0f0f0f3f3f0f0f3f3c0c0c0c0c0ccc0ccffffc0c0ffffc0c0
  | 1, 0 => 0xfcfcfcfcf8f8f8f8aaaabbbbaaaabbbb0000000055445544ffffffcc00000000ffff0000ffff0303f0f0f0c0f0f0f0c0000000ff000000ff00000000aaffaaff
  | 1, 1 => 0xfffffffff0f0f0f0f0f0f0f000000000afafafafafafafaffffffcfc000000000000ffff00003333ffff0000ffffff00ffccffcceecceecccccccccc88888888
  | 1, 2 => 0xaeaeaeaeaeaeaeaeffffccccffff8888ffff0000ffffffccf0f0f3fff0f0f3ffffffffffffaaffaaffffccccccccccccffffcc00ffffcc00ffffffffbbaabbaa
  | 1, 3 => 0xf0f0f0f0f0f0c0c0000000005050505ffff0000ffff5500f0f0f0f0f0f0a0a0afaf8c8cafaf8c8c0000000033333333cc00cc00cc00cc00ccccc0c0ccccc0c0
  | 1, 4 => 0xccccccccddccddccabbbabbbabbbabbbbbbbbbbbaaaaaaaa0f0f0f0f0c0c0c0c3333333377777777fcfcfcfc00000000ffff0000ffffffffffffffffaeaeaeae
  | 1, 5 => 0xffffffff8c8c8c8cfcccfccca888a888ffffcc0000000000bb00bb00bb00bb000000ffff0000ccccffff0000fcfc0000bbbbbbbbbb00bb00ffffffffaaeeaaee
  | 1, 6 => 0xffff0000cccc0000aaffaaffaaffaaffffffffffececececaaffaaeeaaffaaeef0f0f0f0fcfcfcfc0000000044444444ffffff00ff00ff00ffffffffffccffcc
  | 1, 7 => 0xffff0000f0f0ffff0000cc00000000cc00cc00cc00cc0000ffff00000000f0f0f000f0f0f000000000000f0f0f0ffcfcfcfcececececffffffffbbbbbbbb
  | 1, 8 => 0xafafafaf0f0f0c0c0f0f0c0cafafaeaeafafaeae8c8c8c8c8c8c8c8cf3f3f3f3f3f3f3f30f0f0f0f0f0f0f00f0f0f0f0e0e0e0e00000ffff0000ff00
  | 1, 9 => 0xf0f0f0f0f000f00ffffccccaaaa888800000000ffffcccc00000000bbbbbbbb00000000ffffffccffffffffeeeeeeeeaaffaaffaaeeaaeeffff0000ffff5050
  | 1, 10 => 0xaaaaaaaabbffbbffffffcc00cccccc00ccccccccddddddddff00ff0000000000aaffaaffaaaaaaaa3030303030303030f0f0f0f0f4f4f4f4f0f0f0f0f0a0f0a0
  | 1, 11 => 0xf0f0f0f0f0c0f0c0ffff0000fffff0f0ffffffffffffcc00f0f0f0f0f0f5f0f5eeeeeeeeaaaaaaaa0000000000005555fffffffffafafafaaaeeaaeeaaeeaaee
  | 1, 12 => 0xffff0000c0c00303030303030303aaaaaaaabfbfbfbfff33ff33ff33ff333300330033003300ff33ff33aa22aa22fffffff0aaaaaaa00000333355557777
  | 1, 13 => 0xb0b0b0b0b0b0b0b0fefefefeaaaaaaaaffffffff00000303ccccccccc8c8c8c800000000545454540f0f0f0f0f0c0f0cfffff000fffff000b0b0b0b0a0a0a0a0
  | 1, 14 => 0xffff0000f0f00000ffffffff33003300f0f0f0f0f0f0c0c0000033ff000033ff0000ffff0000cc000000000033ff33ffffffffffaaaaaaffffff0000ffffcccc
  | 1, 15 => 0xbbbbbbaabbbbbbaa00003f3f00003f3f0000000011111111aaabaaabaaabaaabffff000000ff00ffbbbbbbbbb0b0b0b000003333000033333333333322222222
  | 2, 0 => 0xffff0000ffcc0000c0c0ffffc0c0c0c0aaffaaff88cc88ccf0f0f0f0f5f0f5f0fffffffff000f000fffffcfcffffececfffffffffcfcfcfcf0f0c0c0f0f08080
  | 2, 1 => 0xcccccccccc88cc88ffff0000ffff0fff0303030357575757afafafaf8c8c8c8caaaaaaaaababababff00ff00ffccffcccfcfcfcfccccccccaaaaafafaaaaafaf
  | 2, 2 => 0x11111111555555553f3f3f3f33333333fafafafababababa3333333300000000fbfbfbfbaaaaaaaabbbbbababbbbbaba00000000ffccffccffeeffeeaaaaaaaa
  | 2, 3 => 0xf0f0f0f0f0f0f000ffff000030300000aaaabbffaaaabbffffff0000ffff003300000f0f00000f0fffffffff30303030f3f3f3f3b3b3b3b3afafafafaaaaaaaa
  | 2, 4 => 0xbbbbbbbbbabababa0f0f0f0f0f0f0a0affff0000ccccccccbbbbbb00bbbbbb00fffffffffffffafaffff0000fffffcfcffffeeaaaaaaaaaaf3f3f3f3a2a2a2a2
  | 2, 5 => 0xffff0000333333333030303033333333ffffffffaabbaabbaaaaaaaaaaafaaafffffffffabababab0f0f0f0f3f3f3f3fffffffff00000033afafafafaeaeaeae
  | 2, 6 => 0xaaeeaaeeaaaaaaaafffff0f0aaaaa0a00f0f0f0f0e0e0e0effff0000c0c00000bbbbbbbb88888888f0f0f000a0a0a0000000ffff0000f000ccccccccc0c0c0c0
  | 2, 7 => 0xababababbbbbbbbbaaaaababaaaaababbbbbbbbbbbaabbaabb00bb00aa00aa00ffffffff444444447733773377337733f0f0f0f0f0f0f0ffffff3333ffff3333
  | 2, 8 => 0xffff00000f0f55115511551155110000ffff000000ffaabbaabbaaffaaffffffffffaaaabbbb0f0f3f3f0f0f3f3f8c8c8c8c88888888ffffffffffffaaaa
  | 2, 9 => 0x303030313131313ffff000033330000aaaaaaafaaaaaaaff0f0f0f0f0f0f5f5ffffffff550055000000000000550055aabbaabbbbbbbbbbfffff0f0ffffa0a0
  | 2, 10 => 0xffffffff03030303cccccccccccc88885151515151515151ffff0000f0000000afafafaaafafafaa00000000fffffcfcaeaeaeaeaaaaaaaababababababababa
  | 2, 11 => 0xaaaaaabbaaaaaabbff00ff00ff55ff55fcccfcccfcccfccc4444444455555555aaaaaaaaaabbaabbfffffcfcfffffcfcaaaaaaaaaaaabbbbffffc0c0eaeac0c0
  | 2, 12 => 0xfffffcfcaaaaa8a8ffff000000cc00000000000050505050ffffcc00eeaacc00ffffc0c0000000000c0c0c0c0c0c0c0c0000ffff0000fff0ffaaffaabbaabbaa
  | 2, 13 => 0xff00ff00cc00cc00ffff0000ffff33ffaaaaaaaaafffaffff0f0f0f3f0f0f0f3ffff0000ffffcc00ffffff00cccccc00ffffffffbabababaf0f0f0f0f3fff3ff
  | 2, 14 => 0x33003355775577ffffffccffffffccababababafafafaff0f0f0f0f1f1f1f1fffffffffefefefeffffffff003300330000ffff0000ffcc33ff33ff33333333
  | 2, 15 => 0xffccffccff88ff88000000005555444400000000fcfcfcfcffff0000fff000005050505055555555ffff00000f0f0f0f88cc88cc888888885500550055555555
  | 3, 0 => 0xffff0000ffff000f0000000055555500cc00ffffcc00cc00ffffccccff00cc00ffffffff50505050ffffffff0c0c0c0c0f0f0f0f00000000ffffffffffffeeee
  | 3, 1 => 0xbbbbb0b0bbbbb0b0000000ff555555fff0f0f0f0f0f3f0f3fffffff0fffffff0cfcfcfcfcfcccfccaaaaaaaaaaaaaaff3300330033333333aaaaaaaaaaaaafaf
  | 3, 2 => 0xffffc0c0ccccc0c0ffbbffbbaaaaaaaafffcfffcaaa8aaa8f0f0f0f0f0f0f3f30000ffff0000fcfc7373737373737373ffffffccaaaaaa88ffff0000ffff3f3f
  | 3, 3 => 0xffffffffffff0000ffffccccffffc0c0afafafafafaaafaa0f0f0f0f0f0a0f0affffffffb0b0b0b0ffffffffffffffaaffff0000330000000f0f0f0c0f0f0f0c
  | 3, 4 => 0xccccccccccffccfffcfcfcf0fcfcfcf0ffffffff00cc00ccff03ff03ff03ff03ffff0c0cffff0c0cbbbbbbbb00000000ffffffffffffff00000000000fff0fff
  | 3, 5 => 0x3333333333003300ffffffffc0c0c0c03333303033333030fffffffffffff0f0ffccffc0ffccffc000ff00cc00ff00ccffffffffffffccccfcfcfcfcfc00fc00
  | 3, 6 => 0xc0c0c0c00000000ff33ff3300000000f0f0f0f03030303000000000ff00ff003333333330303030fffffffffffcfffc00000000000000fffffffffffff0fff0
  | 3, 7 => 0xfffffffffffafffafffffcccfffffcccffffffffffffc0c0f0f03030f0f03030fffcfffcfffcfffcffffffffeaeaeaeafafafafaaaaaaaaa00ff00ff00cc00cc
  | 3, 8 => 0x33003300000000000f000f0003000300030003000000000000333300000000f0f0f0f000ff00ff00aa00aaff00ff33ff00ff33fffffffffffffff0
  | 3, 9 => 0xfcfcfcfcccccccccf3f3f3f3f0f0f0f00000003300000033ff003300ff003300f0f3f0f3f0f3f0f3ffaaffaaaaaaaaaafcfcfcfcfcf0fcf0ffffffffcccccc00
  | 3, 10 => 0xcc00cc00ffff3030ffff3030fcfcfc00fcfcfc000000000003030303ff00ff00ff33ff33ffffff00ffffaa00cccccccccfcfcfcfff00ff0033003300
  | 3, 11 => 0xffffccccffffcc00ffccffccccccccccffff0033ffff0033ffffccccf0f0c0c000ff00ff00000000ffff00ccffff00ccccffccffcccccccc3333330033333300
  | 3, 12 => 0xcc00cc0000000000000000c0c0c0c0000000003f3f3f3f0303030333333333ccccccccfcfcfcfcffffffffccccc0c00000000f0000000ffefefefefafafafa
  | 3, 13 => 0xfcfcfcfcf0f0f0f0fffffffcfffffffc0000000000000f0f0033003300ff00ffffffffffffffffccff00ff00ff0fff0fffccffccff00ff00fffcfffcfff0fff0
  | 3, 14 => 0xffccffccf0c0f0c0030303030f0f0f0fccccccffccccccffffffffff000000ffffccffccffc0ffc0ffff3300ffff33000333033303330333f3f3f3f300000000
  | 3, 15 => 0xfffffffffffffcfcffffffffeeaaeeaaccccccccffccffcc0000030300000303fcccfcccf000f000ffff0303ffff0303ffffff00f0f0f000fffffffffffff000
  | 4, 0 => 0xfffffffffcccfcccff33ff33ff00ff000033003333333333ffeeffeeffaaffaafffffffffaaafaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x600607404035407038060440c5038060041c05d41b018010680d501c060440c06541800c0105c16501c03004150514070180901013501c03048010114030181101010501c030180c03d40e0180901008500c020040d03140700c060300b5028030180902140700c06014045
  | 5, 0, 1 => 0xb42c0040d0414070180c02c19501c2b0182a0114030181a03429500c280080101140709c0602404501c030040c0994070940602404501c240240405940700c060102350880e018010314030180106821501c0e07c0101142001c0300415501c1f0040406540700c06078045
  | 5, 0, 2 => 0x1c36018090314070240c058195028070d40600540700c1103016501c31018010314070d0060240c501c06004040cd4070180901032501c060240c04d40a01c3101801500c06004300694030181103010501c0e0182e03542f00c0602404501c060b80d065407038060300b5
  | 5, 0, 3 => 0x1c06024040f540706c0602404501c010540d06543c0380602404501c0e07c0103140707c0103019501c03018040ed4030041a03416501c3a01809011407018390100d501c2b018010314070e00602404501c35018010314070380903016501c03018040dd40307c01010105
  | 5, 0, 4 => 0x118060040d11543101801010105060060100d1114071041f00404500c0210c04035403018420340c500c060b80d04141800c0600417500c060300b041407104060440c501c03018400114070ac0601029501c030183f0114070180402c13501c0e0041503540700c060f8045
  | 5, 0, 5 => 0x1c030184f01140e0041c05c16501c030184e0114070ac0101016501c0602404135407130060244b500c090301604144a00c010701650d406004040414030184910804512006108040354070240405813501c480180901142d0180103445501c470180903140700c1f030295
  | 5, 0, 6 => 0x1c03018580314070ac0602404501c57018010114070b40103456500c061541a035454038060240c50f00e01809031407104060300b5080070b42c0054030041503410501c380180903142d0b0530040d501c03018011494070b00103451500c1f0040c04140700c06140045
  | 5, 0, 7 => 0x1c63018090114030184201062501c031840901143a008010100d50bc03018600114071041f0040c5038060240417d40700c1f0240c50880e0180101140700c060b85e501c5d018090114070e0060100b51500e1700103140716c0616804501c030180116540710409030165
  | 5, 0, 8 => 0x1c240180903142001c030182e501c670180101140700c0619804500c020040419540e170010105f501c3802404059403018640680d5
  | 6, 0, 0 => 0x800718c060040460800700c041cc16601c031c87101068600c700180101010601c060046f03019601c6e0180101068601c03018041b4296028071b06b0040d601c030040c0586961a8180185a0100d601c03018010840c60800700c6100404601c3801809010696000070180402c195150200380601029601c031a00c0a4166
  | 6, 0, 1 => 0xc010101604080601c6c1ac010340c61fc200180101019601c03170010105f600c061f80d03010601c030187d1f07b601c0e018011bc0c615003008010100d6060030187a0100d601c03018431e40d6028071e0060040d601c03018010107761d80700c5c00404600007038060100b51d4060040403410601c3801801010746
  | 6, 0, 2 => 0x1c060040d0308b601c6a13006024046228060040d03010601c032240600488601c030188702404601c030185a0108661fc20038060040460bc030040403416601c030180101085621003018820100d603853018040342960000700c060300b501c83018010100d608007104040a416606003018820100d60600600404034816
  | 6, 0, 3 => 0x38060040423410601c95018010100d60000700c060b80d51fc2000c060040c601c91018940100d624c030180901010601c92244060040d6080070e0010101662400700c060040c623c030188e01068601c2c018090101960bc0301801010866080030180402c106018010108d06410601c031c0010101662300301804034296
  | 6, 0, 4 => 0x1c03018010109b623c480188e0100d601c1b0180403429601c030180101062600c061901c0349a60040d030160641060382c14c012640d601c410182a010696130060049803410601c06010970a419601c0e0b0060240460f00e0180403429601c9600c0602404601c48018010340c6000070180901013523c0700c060240c6
  | 6, 0, 5 => 0x38a20040403416601c030b0060240c6038010340c05810601ca10180d03029600c060048d0301062800700c0600404600c06010880a410601c03018040349f601c0e0180425c296210030185a0100d601c030180419429601c03018090109e601c9d018010106960800700c062700c601c030182a01074601c061900d030196
  | 6, 0, 6 => 0x80070382c004996000030180903010501c030189703029601c03018012a40c62a00700c0101016601c030180129c69601c0301801010a6601c410185c0040c601c03004a5030166028071e0061680d600c060100d29010601c030b006004a36000070c40600404501c0e018640340c608007104060240c6080070b001264196
  | 6, 0, 7 => 0x1c03018040a4b2601cb1244010100d62c003018640700d601c03018090100860800711c060240462bc0700c0601029601c03018ae004046000070d8060240450f00700c061680d601cad018010340c600c06004042b0106000070240405819501c4c0049803416601c0619004034ab608007090060040c601caa018010340c6
  | 6, 0, 8 => 0xc0623804188ba6000070d40600404501c41018b902404601c061f4090101962e00700c0601029601cb7004042d816601c780185a0340c6000070380901016501c03010880a416601c030187c0102962d40700c0602404601c03004042d01660800700c2a01016601c030185a1a00c600c062cc7b0341060e80600404034106
  | 6, 0, 9 => 0x1cb701804034a460000700c0903016501c2c1700101019601c060240422019601c0e0187d02404601c060100d0a4c0601c030100d29016600c06004041b4106000070ac0600404501c03018641a00c601c060040d030bf601cbe018010340c601c0300488058bd601c2c00499034bc601c03018bb0106d600c011a00c058106
  | 6, 0, 10 => 0x1c0e0180901088601c03018040a4c760800e0180101008600c060100d31810601c012d80c05819601c03018043142960280700c0602488624c03170010101060282000c0600408600c060040431010601c03018c302404601c0301804034c26284060108d0a410601c0301029058696080071040630404601c0301804084296
  | 6, 0, 11 => 0x1c030181d0106d600c0600404034cb63280700c060248861fc202f80600404606003004042d816601c0602404064696150200380101016601c0e004b603016601c030040432416613018018012600d601c030187c0107b601cc80180101069601c3a0040403416601c030187d0240c601c0e0b05c0040460800302404058106
  | 6, 0, 12 => 0x1c0e018090106960280301801070b661d80700c0600488601c06004040647460800711c0634004601c030041403016601c030b05c0040c601c03018092200c601c060100d33c19601c012640d15819601c6e01804034cf6328071040600488601cce00c060040c600c060040d030cd61b018018010340c600c0600404040cc6
  | 6, 0, 13 => 0x1500a00c060240461503a350010100d601c03004d303016601c030100d31816601c0e0180101074601c0630c0d34819601c0e01804034cf601c0e004990345660380600404070b6601c06004ac030196080031c87101010600c060040405c10600c061540d03010601c03018d101069601c41018012200c6284721c404034106
  | 6, 0, 14 => 0x230030040403416601c030180d030cf600c0600404194106364070180901019600c01010d805810601c480180403429601c410180103069601c0e018c3034d2601c470180101088601c0301801010d76038530040403416601cd6018010100d601c030180903069601c0e018012b00c606c060040403410601c0301809354046
  | 6, 0, 15 => 0x1c03018c1010886374ad018010100d601c470180101069601ca1018010108d60380403429058106028031901c0341660000700c1f0040c501c030185a0349a636407038060240460800700c0637004601c03018db0302960100d0a416064106080071040601073601c03018010307460800700c062ec0c601c0301809010da6
  | 6, 1, 0 => 0xc010108805810600c061f00101010600c0d0302905810601ce100c0600404601c030040419416601c0301801010e060600301804034c6601c031c0060240463640700c060240c601c030185a010886080780180101010601c1b0040403416602803018df0700d6378060040d03010628406004041a01060f00e00404034166
  | 6, 1, 1 => 0xb40600404034106284061f47b03410601c4c0184b03429601c03018c101069601c0600404034e76080070e00602404601c0301864010886118060040403410601ca10040d03016601c030187b178e6601c411c0060040462e0030180101010601c0301801010e5600ce40040d38c10601c03388060040c60800709006010296
  | 6, 1, 2 => 0x6c060041c0349a601c060100d0a4bf601c0301809010ec601c910d40600404600c06004040841060000700c010540d501c0339006024046060060040412c0d601c030185a01069601c0301801010eb601c380185c004046080030187d1ec10601c0301804034ea63a418018010100d601c03018013a00c60800700c0610c046
  | 6, 1, 3 => 0x24c07104060240463c00600404034cd601cf00180403429608007104060100b62e00700c0101016601c031f00101016601c030182e034e661500a00c5c00404615003350010106563280700c0602404601c0300404058b2600c0600404040c7600c06004ef03010601c03018ee0040c601c03018640106963b403018010100d6
  | 6, 1, 4 => 0x1c03004040841660880700c060040c60800301801010f2601c03018bb0106861a818018010340c601c2c01801220196000030180402c10501c062340c0a419601c03018010105e63c40700c0600404601c06004042d8bc600cd410c040345f601c010100d058c0601c03018010440c61b06b0040403410601c0301804220736
  | 6, 1, 5 => 0x1c410180422029600c060041a0349a601c03018041cc69608007104060a804601c03018ee1f47b601cb70180101021601c0e0b006004886060030180423429601c0e0188d0302961e0060040403410601c060040903019601cce00c0601029600c060100d0a4cd61b01801804034296018010100d22c10600c060046f030106
  | 6, 1, 6 => 0x3018420100d52c003350010200d601c721c40d03019601c0301809030f8601cf7018010106863d80e018010340c60800700c0615404601c03018430100d6120060040403410601c03018f50340c601c0625004034f4601c0e018010240c62e0070180103019601c030181d0340c601c0600404034f3601c030185c0a8046
  | 6, 1, 7 => 0x1cb7018010106860800701801010f4601c0301809010fd600c2c0180901010601c0301801010fc601c0600468030bc601cfb018010100d6060031c8710100d601c0e1c8710340c601c0301801010fa601c41018040a469601c0301809010f9601c380180101088600007104060240c500c060041c0849a62e007038060040c6
  | 6, 1, 8 => 0xc061900d0301060280700c5a03416601c4c018bb12c0d601c03018042200b601c480040403416600c06010970a410601c03018b902488601c03018013fc0c601c38018010106960000711c0602404500c061680d0301060280701801034fe601c06010c40a4196150200380602404601c0301801010146038060700d030296
  | 6, 1, 9 => 0x1ca10100d0a41661b0181ac010100d6080030b00126410601c031c8711a00c61e006168040341060800700c061ece6624c071045c0040462842c0049903410601c6e018011a00c6150033500101068621003018010340c601c030190001088601c640100d058196130060044b03410601c03004db03016601c0e01804310296
  | 6, 1, 10 => 0x1c030180101105601c030182a01088601c03018550100d606078018010100d601c031680d03016601c0301904010696060030180101068640c200380600404601c03018c403029601c030180402c69601c060040d030ab601d0200c0602404601c0e19004034166080071040901016640403018a21ec0d601c060040d030fe6
  | 6, 1, 11 => 0x8007104721c404600c061f40901010608007094060040460800700c0601044601c4c0044b03416601d07018010340c6004042d81606410601c060040418819601c03018ee01029601c031900d03016600c430100d058106080070900101016601c03018940100d601caa0040403416601c06004044180d60000302404058105
  | 6, 1, 12 => 0x1c0301909034a460282001c9101801601c010100d058bf601c4c00c06160046080070180c0a41960800700c0634404603801010b605810623c030188e1a00c61b018018bb0100d601c03018014200c601c0e0180101062601c030182a01069601c4c00c0105c16601c03018df0340c6060030187d1ec0d601cb7018640340c6
  | 6, 1, 13 => 0x1c03018010110d601cf0004040341661500e0180101088600c012d80c05810601c03018011880c6150200385c0040460800709c06004046080070380603029601c03018044302961a818018040342961500a00c060048860f00e0180d03029600c2c1700101010601c03018010110b600c060240422010600d0a00499034106
  | 6, 1, 14 => 0xc010100d058cd61b0180040403416601c060340c0a4bc6130180180112c0d6038060040403511601c060040436019608007244060040c615020038061f804623c030188e01062601c6c00c012b00c601c03440060040c601c03018090110f601d0e018010100d6060030185a0340c60800700c061e804601c3a0187e0100d6
  | 6, 1, 15 => 0xc06004ac0301062e00700c0602404601c030180421829601c4101801010b2601c030240422016601c030187c02404608007018d0010196060780185a0100d601c03018014480c601c0e01801010d8601c0301809010b2601c030b00622029601cce00c010101661500e0180101069600c060100d33c10600c012640d158106
  | 6, 2, 0 => 0x1c030180d45829603806004040708d608007104061f47b601c03019150040c601c4c00c060240c60f0030180d450296080070380634004602803018010708d601c480180101062601c03019130040c600c0630c0d3481062e0071040600404601c0301804234a4601c410040422016601c410187c00404601c4c0181d0100d6
  | 6, 2, 1 => 0x1c0336c040a41660800700c063400c600c02004040345f601cb70b0012640d602807244060040d601c030191902404601c031c87101088601c410040405869601c03019180302963640301809010106000070e00602404501c6e0180d03029601c030240405869600c060700d0a49a62e00700c0603029601c030180445c296
  | 6, 2, 2 => 0x7104060100b501c0e018041a029601c91018010111d601c3a018430100d601c060100d0a4ab601c031c87101069601d1c018010100d61280700c0101016601c030187a0100d601c06010680a41960802f00c06004046210030180403429601c03018c30240c6038010700d03016606006004040351b64680e018010340c6
  | 6, 2, 3 => 0x1c01010170581961fc201040600404601c030191f0340c6210030b0012640d628406004042d8106060030b0012640d6080070180101032608007018010301360800700c061f80c601c0301809010e6601d1e018010340c602807358060040d601c78018010349a601c0301804234c6600c060040c040cc601c030187e010656
  | 6, 2, 4 => 0x494060040403445601c033b801010166038060108d0a410601c0e0040405c16601c030180101124648c0700c060240464880600404034106038060047b03445601d212440600404606c060040d03010601c2d0b0010100d601c06004090101360800700c0601073601c0301920004046080070d0060040c60180423429064106
  | 6, 2, 5 => 0x3280700c0630488601c061f804034c06080071300600498601ca1004042d816600c060040404080601c0301809010ba602803018550700d601c030180426c29601c410b00602404601d070b0012640d601c030180418829600c060740403410601c030180101128601c780180101069601c03018010112760800700c06011266
  | 6, 2, 6 => 0x80070900602404600c0610804034ba601c0301801220fd600c2c018012201060280700c0619088600c062340c0a41061c8710100d0641062800700c06010296080070d8060040c601c030041703016601c03440060102960bc03018010100d64ac0700c06004046080070040c058196028030181c0352a64a403018010100d6
  | 6, 2, 7 => 0x1c06168040348160bc030187a0100d601c240185c004046038721c40403410601c0600404234bc6000540380602404500c060040903010608007038010301661a8180040403416601c031c00600404601c380182a01069601c030187d1ec69601c03018010112c628406004680301060f00e0040d03016600c0600404218106
  | 6, 2, 8 => 0x1c060240403019600c721c40d03010601c034402c00499601c0300404058806080071042c00499601d2f018010100d61e0060040d04045601c030180d4b829601c03018430106562e0030180103010632807018090101964b40700c060040460800700c06010a4601c3500c0600404601c5b00c060040c6080070e006004046
  | 6, 2, 9 => 0x21003018bb0100d601c030187e010686080070e80600404601c06004041781960280700c060240c601c060040428c19601c030b00122016601c8a018010340c601d34018010340c601c0301801011336328070380602404601c03018551ec0d601c5b00c064c804601c060040403531601c010340c058bc6404030188e4c00d6
  | 6, 2, 10 => 0x3280700c060240c6018010100d3f810601d3800c0602404601c0e018010105e601c03004044dc166028030700d0a416601c0e01801010a3601d3600c060040c6018010106806410601c0e018090100c60280700c06004a360800700c06011356000071040901016501c030040421816600c060042103010601c03390060240c6
  | 6, 2, 11 => 0xc5a0100d05810601c6e0040d03016601c030189c01088601c03004044e816600c010700d0589a603806004041a01063280700c06004a362e00700c0103016601c030040445c16600c06010c40a4106038040700d0a416601c410187d02404602878018010341062a00700c0600404601c03019390100d60f0030040d450166
  | 6, 2, 12 => 0x1c410b05c00404600c640100d05810601c410180901088601c0301801010b460800700c060a80460f00700c060240460800700c06010c6601c03018011780c60187d1ec0d06410601c03018014f00c601c0610c040341960bc030185a0100d61fc030180101069601c6e018430100d64ec0700c0600404601cce00c06024046
  | 6, 2, 13 => 0x1c4c00c060100b601c0301804034a4601c03018010113e600c0637c0403410601c1b018550100d601c030189c01069601c0101068058196038061f47b0341061e0060040d03010601c03018010113d601c0e018430100d6210030040403416600c06004040680d60e8d4004040345f601cb701801010b6601c03018bb1a00c6
  | 6, 2, 14 => 0x5000700c060240c601c03018430340c601c03018010113f601c0e004041a016601c410180901069625406004040341064040700c0602404601c060040405019601c010100d058ab6000540385c00404501c03004041dc166060030180101086601c240180101088624c0711c0602404600c060040442010608007018040a4136
  | 6, 2, 15 => 0x28071b0061680d601c0301801010c9601c03018013e80c601d070040403416601c030187d1ec5e601c2401801010696038060040d0304560803c0380600404601c3a018010100d601c41018010107460280700c0603542601c0e0180101014600c060040418810601c030180450429601c06004b603019601cf7018011a00c6
  | 6, 3, 0 => 0x1cf701801010626080070d80601029601c030b001264696080070102905819601c03018010500c601cb7018011a00c601c0300404420166080030180c0a410601c03018b9004886080910180101010601cb719004034166284060340c0a41060600301801010b6601c0e018012d80c608007018010103d60800706c06004046
  | 6, 3, 1 => 0x18010100d51c10601c030187d0b80d601c030040451816601c0300404188166018010100d51410601c030180101144601c030180134c0c608007038040a416601c6c0185a0340c650c0700c0600404601c0615404034196364071040602404601ca10180423429601c030180d03142601c380180103069601c0600404034516
  | 6, 3, 2 => 0x800700c0c0a416601c060a8040646960800700c0653004601c03018044a0a4652c030180101069601c03018090114a601c0301801010cc601c030180101149600c060040436010601c034400101016601d4800c060240c601c0e018550100d601c0301855010216060031680403416615003350011a00c601c5b00c06010296
  | 6, 3, 3 => 0xc060040454010601c03018090114f6080070b40600404601c03018550340c601c5b1300600404608003018d001010601d4e004040341660800700c060440c601ca11c8710100d606003018011a00c60280701801034f46080071180600404601c0403429058bc600cd4004041945f60800700ce4004e3601c03018010114d6
  | 6, 3, 4 => 0xe8010100d05810600c0601029040c7601c1b018010100d601c0301804294296080070180903019601c060040425c19601c03018090109a63c0060040d0301060f00e018010100d601d54018010340c601c030180d0312a601c030180454c44624c0711c5c00404601c0e0182a01069600c060040403552601c0301804544296
  | 6, 3, 5 => 0x1c0e0185c0040c655c0e018010100d608007038060240c601c0e0180101097601c030182a0306960b0012640d06410601c0600404474f4601c030180101065601c060040d030f4601c0301809011566244060040403410601c061ec0d39819601c03018bb01088601c061700103019601c4c00c0901016601c0301804554296
  | 6, 3, 6 => 0x1c03018bb01069601c035780101074601c030195d00488601c03018015700c601c6c3380600404601c03018010115b601d5a00c0602404601c03018010115960382c00499034106080075600600404601c030180417829601c0e0187b034e6601d361300600404601c030180428c29632807090060240460f00e01801034d26
  | 6, 3, 7 => 0x1c410b00600488601c0e018b90240460280700c060100b62c00314c012640d650c2f00c0600404601c06004040356162bc0700c0600404601c030b0060248862c00700c0602404601c03580060040c601c03018010115f601cde018010340c601cf70180d03029601ca10180101068600c06010680a410601c062e409010196
  | 6, 3, 8 => 0x80071200600404601c03170010114a600cd40040d0305f601cb70180d0302960800711c060040c601ca10187d1ec0d601c030180901081601c41018010240c60f00e01801034e360800759006004046120060100d0a410608007018c101019601c030187c004046230030185a0100d601d63018010340c601c0301909035626
  | 6, 3, 9 => 0x38010101c2d816601c03018040300b600c010101705810601c03010680a41662e007104060040c601c0600550030196038060100d0a445601c03018b90240c60800703806304046028030041c2d8166028071a8061680d62e00700c060240c6080070e0060a8046000070900602404508007004040581363280700c060100b6
  | 6, 3, 10 => 0x800700c063040c601d6700c06004046028030181c034a4601c5b00c062ec04601c0301801010c7601d660040403416601c030180405029601c380180101165601c0e018015400c6328070180122019601c0301801010c5601c06004041bc19601c030180d030446284060040423410601c2b0180101069601c0301801010216
  | 6, 3, 11 => 0x1c0600498034f96284010340c05810601c03018040b80d60800700c061680c6364070d8060240462e00700c06004f8601c03018010111d600c010106505810601c6a0185a0340c6328070380600488601c0e018010106f601c03019190240c601c1b018640100d601c38018040a469601c060048803019601c03019680100d6
  | 6, 3, 12 => 0x1c060040c06469608007130060044b601c0300415034566080070d80101016601c061a00c0a41965ac060040403410600003008010100d50800700c061900c601c030041c05c16601d6a130060040d65a40700c060040c6060030180d030296080030040c05810601c0e018012200c606091018010100d601c030b0010540d6
  | 6, 3, 13 => 0x328030180901010601c5b00c0101016601c030049905056601c0e0180103069608007018010104d601c03018820340c601c0e018680302962c0035bc010700d601d6e018010100d608007018041cc19601c03018010116d601c030196c0100d601c030b00126414601c06004040348b65000700c060100b601c031c87136c046
  | 6, 3, 14 => 0xc062380d030ba623c03018420100d60800700c065d004601c030182a01165600c06024040301065cc0700c060240463c0060100d0a410601c48018010100d608007038060107365c80e018010100d600c062ec0d03010601c060040403571601c030b05c0048862c00700c5c00404601d481300602404601c030040d5c0166
  | 6, 3, 15 => 0x1c030180901056601c030040429416601c030180101177601d7600c0602404601c6a3380600404601d3600c0101016601c03018014900c601c030186401021601c70018010101960800700c0603073601c5d018010106960280700c0901016601c03019200040c600c060040417810601c030180101175600c060040428c106
  | 6, 4, 0 => 0x1c01010b6058bc61200623804034ba64ec030180101069601c030040428c16601801010b606410600c0610c0403410601c0302404030166080071040603029601c03004045e416601c061f80d03019601c0301801010a9601c03004045e016601c6e0187e0340c601c0e1c0060040463280700c0901016601c030180149c0c6
  | 6, 4, 1 => 0x1c03018045ec296080070180402c19603806004042d810600c010106805810601c4c00c0600417601c6c00c060240c601d7a018010100d601c031c0060040c601cce00c06160046000070b42c0040d50281b018010700d601ca10b0012640d601c030185a01068601c035780602404601c030040417816601c0e0187e0340c6
  | 6, 4, 2 => 0x1c3a0180101065600c06004b6030106028030181c23429600c060100d50810608007038060100b600c060040405010601c3800c0602404624c07018090101960800700c06010cf60800700c0126456601c03018640106860800711c0601029601cf70040d030166080070e0060040c601c031840101069601d4e0180d030296
  | 6, 4, 3 => 0x1c06010880a4196080070182a01019601c030187e1a00c601c3801801010b2603806004040357d6080071040634004601cb70040d0301661b00616804034106038060101c2342960800700c0630cd2601c03018014cc0c624c07038060240465000700c0901016601c0310c0403416601c380180102404601d7c018010340c6
  | 6, 4, 4 => 0x2803018010680d6608030180403581624c0700c060240c601d3800c060240c628404034290581066000700c060240460000700c060440c501c4c0180403444601c035fc060240460280700c06220296018011a00c06410601c03018010117e60800700c060300b6038010100d05845603806288010340c601c060048d030196
  | 6, 4, 5 => 0x1c060102906469601c6c610010100d60000701809030195028031c8710700d6038060046803010601c03018012209a601c030040405016606003018010108d660c030180101069601c0e018012340c6080030102905810601c0e0180422029601c91018010349a6080070900630404608007038060a804601c060100d290196
  | 6, 4, 6 => 0x1c03018880302960800700c060a80c60f00700c060240c6028030180107021601c4c0185a12c0d6080070180901013600c060100d4a810601c0317001010566038721c4040700d601c06004046140d601c06004042b019601c0e01804034a4615003350430100d601c38004040586963280700c0622029600c0615404034106
  | 6, 4, 7 => 0x1c910180101069601c030182a02404601c0301801031656018010100d3d010601c030180d030a46038061f4a21ec0d601c011a00c05819601c03018014f40c601c0301809010696328070900600488601c0e01801010ac61500700c060240c6060030040d03016601c061700101013601c0e018040a469600007038060240c5
  | 6, 4, 8 => 0x803c038060040c601c3a018010340c6080030180903010600c060040425c1061280700c0600404624c071700101019601c030040441416601c060040431019601c031540403416601c03018090104b62c00700c0600488601c030182a010b2601c0e0046803016601c030180c0a469606138018010100d6080070c406004046
  | 6, 4, 9 => 0x1c03018011b40c601c03018044a029601c03018d001088601c030180101186624c070385c00404600c061ec0d39810615020038060040c601c0e01801010c46060030180403542600c0617001030106080070d80602404601c03004040540d6080070240405819601cb7018550100d600003018010680d53c0010100d058106
  | 6, 4, 10 => 0x244060040d04045601c030040d62416601c030180901130601c5b00c0602404601c03018010118860bc030180403429601d87018010100d60800700c0607404601c0301804314c66080070d40600404601c0338806004046080070380901016601c030a80405869601cce00c0616804600c0616804034cd61b0180185a0100d6
  | 6, 4, 11 => 0x63018018010100d601c03018d001069601c030180d030c6600c062e40901010601c031c006010296080071c87101019601c060040405c1960f0b7018010100d624c0700c5c0040c601c0301801354b2601c030198b034cf601c6a00c060240c601c03018010118a601c035fc5c00404600c061541c0349a6080070ac06004046
  | 6, 4, 12 => 0x1c030180163c0c601c0301801030cc601c030187e01088600c06004043bc10608007038721c404601c03018010118e601c0e0180101017601c6b0040403481603853018010340c6080071040103016600c060100d110106080070e00601029601c030198d0100d60800700c0903016601c030181f0040c601c060108d0a4bc6
  | 6, 4, 13 => 0x800711c0101016601d4e0040d03016601ca101801010b6601c1b018010102161a806168040341061500700c5c0040c6028910180103410601d90018010100d60180d0302906410601c060040419419601c6c1300602404601c6e0180101065608003018c101010601c01010d805819623003018010340c601c0600404220136
  | 6, 4, 14 => 0xc061e8040341061d80700c0602404601c03018010110c601c060040404c69601c030187e010696038062880403429601c721c404034bc63280710406024046038060340c0a410601c0e0180101065600c060055003010601c0e004043601660800700c721c40c601c030b07000499601d9100c0600404601cb70100d0a4166
  | 6, 4, 15 => 0x1c0600404064b2600c06004880301060800701801010fe601c03018011940c601c03004d8030166244060040d03010601c4101801010a3601c03018090105f601d22018010100d6038060049903445601c0301809010a3601c1b018010340c601c03018a503029601c41018090100c6328030180122010600c06004041bc106
  | 6, 5, 0 => 0x1c03658060040c601c0301801010806230030187d1ec0d601c036540600404601c03019940100d601c36018010108862e0070180101019601ce40040d38c19601c060040403593601c030180464829601c030181d0100d601c010108805819601c061f00101019601c0d030290581960282001c7801801600c0620804034106
  | 6, 5, 1 => 0x60030100d0a416601c0e0040422016601c0e0187c00404601c0e0340c0a4166080070187d1ec19601c030b00600488602807118060040d6080071740600404601c0301809010f8606006004042600d601c0e01801010b260280765c060040d63d80e018010100d602803018a21ec0d60280700c0122016601c030185e030296
  | 6, 5, 2 => 0x1c36018010106960800700c1f0040c63280700c0122016601c010101606469601c030180122056601c060040408419601c031e80403416601d99018010340c601ca1018011a00c6028070b4060040d601c060044b034f9601c03018040359862e0070380600404603806288041ec0d600c061a00c0a410601c0e39001034e36
  | 6, 5, 3 => 0x813b00c0600404666c0700c060040c601c46018010340c601c0e0040405869640403018640700d601c0e0180101021601c030187a01086601c030048803016601c030187c0040c601c06004ef0301960800e018010105f66680700c0602404601c06004041a0bc608007038061f47b6080071e0060040c608003018041cc106
  | 6, 5, 4 => 0x1c061f47b034bc628401010b605810601c060040d030c0601c3a0180403429601c0301804674cf601c2d018010340c600c06010620a41060800700c060119c601c03018014600c601c0301801010ff601c0e018013bc0c6
  | 7, 0, 0 => 0x1c03018010106d205d9f01c031c8710100d701c030180101068059c0001c0600404034fe60282001c0301809011c0a00c065bc010700d701c030180403429399c5400c061f80403410701c03018010107b1a5c0767803018010100d700007018010106806590101c0e018010100d7080070380600471011c0001c03004db01016601c06004042640d2f1c0000c0619004034106
  | 7, 0, 1 => 0x800700c0600471031c0001c0e0180101068601c1b018010100d269c1800c0600404034f9701c6c130060044b035c0001c030180431029601c03018011a1a2031c0001c0600404034ab60280700c0617001011da101c030187e0100d7080071b04c01801011c00028071e0060040d601c03018010100d681c0700c0600404034c6701c030187d004db011c0700c060340c0a5627
  | 7, 0, 2 => 0x8f00c062380d03180001c061f47b03419601c030180169c04035c072dc72018010100d73282001c0301809011c0700c06698010100d701c06004710100d2f1da501c03018010100d71500700c06004041a1c0700da4018010100d700c0600404034bd041c0763003018010340c701da300c060100d0a5d5a23003018010100d7080074d80301801011d0101c03018010340c7
  | 7, 0, 3 => 0x7038061f47b03580001c78018010340c60800700c060040428dc930800700c06010297080071040600404031c0700c066a0010100d71d82001c0301801011c0700c06004041a114701c4c00c061f804035c2001c03018090100c7018010100d0a419041cca01c030185c00404701c030187e01008035c0700c06288041ec0d74048f00c0623804035cca0800710406004047
  | 7, 0, 4 => 0x1c72018010340c065c9100c06004040341070002001c060102906580700c060100d0a4ba70000700c060040442180e018010100d0a410700c2c004042640d041c0a00c06004640700d701c1b00c0600404035c03018011ec0d04045701c03018041ec0d399c2001c03018010105f700c7d0040403416041c0700c0630c04034e67000072dc061900403580700c06170010100c7
  | 7, 0, 5 => 0x3004042d81604180001c030180101062600c060040d03029041c1800c72018010100d701c0e1c8060040d031c00080070380601029667c071e00600404035c2001c0301801010f87028070180403429065d0101c030187d1ec0d70280700c0600498035d9f01c03018010106876a40700c010100d059da901c03018f50100d701c03018011a0ac031c0700c06004d5010697
  | 7, 0, 6 => 0x382c018010101c035c0700dab018010100d75000700c0617001011c0008007244060040466682001c0301801011c071a8030180101068702803018011ec0d041c0a00c2c018010700d702807038060100d0a5c4c00c060040d0301075002001c0301809011c00060030185a0100d601c060040403419269c06004041ec0d06410701c0300404034166a9c540800700c06010297
  | 7, 0, 7 => 0x280700c0600404221c0a01c030180d030297038061f4a200404035c0a01c91018010100d701c4c00c0600404235c07018040340c0a419701c030b00600408035c0001c060100d0a4bc602807130030040d059c0703806004040349a701c030180101021269dac01c03018010340c7080071e00301801011c0e018010107b03410767c0700c061f47b035c000800700c06030296
  | 7, 0, 8 => 0x80071b003018bb011c0001c4c00c0602404601d3800c060100d0a5c0700c0600471010687080070e006004041a5c7f0800700c0600404701c03018010340c269c0700c72018011a00c700c060047b0340c041c0700c060040d031ad701c0314c060100d0a5c07038060100d03029700c0630c010340c041c0700c06004045400c701c03390060340c0a5d0101caa018010100d7
  | 7, 0, 9 => 0x80071a803018040a5c2001d4800c06024047028072dc060047b035c0001c0301804460296000071b8060100d0a580a01c03018010106976c003018010100d041c0700c060040d031af72c007018010100d065c0700c06004040345f70000700c0600404361807130030040d0301672c0071b80600404035cca01c03018010108876b8074d00600404035c0700c0635001010687
  | 7, 0, 10 => 0x1c0330c010340c059c0700c060040d031b37080071047201801011c0e0b053018010100d70000e004040700d0599b201c03018010100d701c030b05300499035c0700c0600404035b173280700c06004041a5c0756803018010340c70f00700c060100d0a5c00028030041c0341660002001c03018d0011803018010100d39810701c03018010108d041cb001c0e018010100d7
  | 7, 0, 11 => 0x80071b00300404059c0700c060100d45029701c03288010100d059c030195d0040403410701c03018016d40d031c0e0187d004040700d701c4c00c060100d509c0700c010340c0581072c00700c060040d031c2001c6a1300600404700c060040d030106d1c0700c0600404030697028030187d0041c035c2001c030188700404701c03018041a00c0a5db001cf7018010100d7
  | 7, 0, 12 => 0x2001c060040404d8030186b004040341070800700c060a8041a5c8f0800700c060040c701c0300404034e6059c000800700c061f80461301800c060040d031c0700c060040d030817080070185c00404065c9308003018010101075000700c0600404221c071b04c0185a0100d701c065bc010100d065c2001c2c018010101974040700c060100d0a5c0001c2c00499034196
  | 7, 0, 13 => 0x1500700c060100d33dc2001c03018010109e701d8c1300600404035c07568030187d1ec0d7080030180101016041c0a01c030187e0100d7080070380617001011c0001c03018041a029601c4800c0600404035c0700ce400404034567284060040403416041c07038065bc010100d700c0600404034102e9c2001c0e0b006004047080072580301801011c0001c0e0b0012640d6
  | 7, 0, 14 => 0xc010100d0581017dd8201c030180403429701cf7018010100d2e9c070b00600404034bc76e82001c0301801011c0a01c03018011680d701c030196f0040d031c0700c066e4010100c70800700c2c01801031c0700c010100d059b873740700c0600404035c0700c060100d0a5b7700c060040d03010115c0700db6018010340c75000700c06004041a5c0700c06004041a5657
  | 7, 0, 15 => 0x700c01010170599bd01c78018010100d7080071040600409011c06004040340c06410767c0700c2c00499035c00080070040405819601c03018016f00d031c0700c010100d058ba700dbb018010100d041c0728406004040342970002000c060040c04180700c061f8040340c7000a1018010340c0418930800700c010101670800700c060040446dc2001c030185c0040c7
  | 7, 1, 0 => 0x6fc2001c0301801011c0000c06004090101060002001c0e0040405980700c7201801010887028070040403416065dac01c030180403429700ce4018010340c041c2001c03018b902404701c6c00c0607404035c0700c060045a0340c702803018010340c041c076f803018010100d70800700c0600404021c8c00c061f4010100d700003018042342904184c00c060100d0a4107
  | 7, 1, 1 => 0x2001c030040c05982001c060040422019701c030180403429269c2001c0e0187d00404701c060040403456065dc001c03018010100d702807038010100d059c0700c06004042940c70280700c0600404235d3800c060040403410701c03018011900d031c0001c5b00c060040461502001c0300404059c071b82c018010100d7080070187d00404065c0e018010100d030107
  | 7, 1, 2 => 0x280700c010340c059c0700dc1018010100d70f003018010100d041c000280700c0602404601c0e018010100d159c07130030100d0a4167080030180101099041c0a0800700c0600488701c010100d03016065c0700c0600404070b670000700404034162f182001c03018c3004047000031c8710100d0418a1018010109903410701c031c806004041a5c0728406004041ec0d7
  | 7, 1, 3 => 0x800701801010191a5c0001d3600c06004046028072dc060040d031c03018010106803010701c0314c010100d059c07038010100d03016701c061f4010100d2f1c03018010340c041c370800700c0101016709c0700c2c018010340c701c03018010108d031c0700ce40040d0301670800700c061f401031c8f01c0301801010687060030186b00404035c2001c0e01801010887
  | 7, 1, 4 => 0x700c060240403182001c0e018010106970800700c0600404589c8f01c48018010100d740403018010100d041c2000c06004710101070800700c0600488031c0001c03018bb0340c628406004710100d041c07568030180403429701c03018010340c159c074e0030040403416700c060100d0a562041c003280700c0602404601d7600c060040d031cca0800700c06004887
  | 7, 1, 5 => 0x1500a0800301801011c0700c060040901088701c6e0187d00404035c2001c4c00c061680470f00700c010100d059c071a84c0185a0100d701c030187d1f001011c0001c03018010105e601c030100d0a416041c0001c0301801010a36080071a80300404059cb001c03018040342976b82001c0301801011c0700c2c0180101068763003018010100d041c0001c6e00404034166
  | 7, 1, 6 => 0x800700c0600404369c07130030187a0100d73c0060040403410115cd9080070180101019701c6c018010100d3e5c8f0800700c0601029701c03004041a00c059c4c0600301804034297404073dc0600404035c0001cf7018010340c601c030180403429205c001e006004040341060800700c060040c1a5c2001c03018013540470000301801010680418072dc0600404034167
  | 7, 1, 7 => 0x1c060040d03016065c03018040342904045701c4c00c0620804035c0001c06004042d819601c4c018010100d205c0000c061f47b0341063642001c0e01801011c005000700c060240460000700c0610c040358b001c030b0012640d701c0301801024041a5d0101c030040403416701c3a018010100d17dc071b003018011a00c701c030040403514059c72018010100d064107
  | 7, 1, 8 => 0x280700c060100d4a9c0700c0600404035c47150071b8060040d031c0001c0e01801010b660000700c010106805980700c06004db0102970280700c0615404035c00038060040403445601c030187d0040d031c3c01c060040d03019701c0301801010622e9c2001c030b00601029701c0301801010692c9d0101cb7018010100d703872018010100d041c0001cb7018010340c6
  | 7, 1, 9 => 0xc06004042600d041c0001c030180101014600c72018010340c041c2001c6c00c0602404723c07018010100d2fdc3c01c0e018010340c70800700c7001801011c0008003018040a41060800700c06010291cdc0700c0600404035c6701c03018010100d715cd90800700c060040c706003018010100d059c00284060100d0a410601c0e018010340c059c5401c060040d030197
  | 7, 1, 10 => 0x800700c06004043b1c0006003018010340c60800700ce401801011c03018010100d0409a70280700c060044b035c0a00c06190040700d77200700c0600404035c0a00c060100d0a41070000700c06004b603180001c380180101069601d38018010100d3e5c0700c0600404035c7715007038060040d031c0015003350010340c601c03019090100d0a5c0700c061f401010687
  | 7, 1, 11 => 0x1ce900c060040d031dac01c030040403416700c060100d03029041c000800700c040a416600c062cc010100d041c2f13003018010100d767c0700c06004042d9c0713003018640100d701c03018011a00c059c0700c060048e01068701c030180d03029399c4c00c010100d05810700007018011a00c06580001d4800c0602404602807018012640d065c072dc06004042640d7
  | 7, 1, 12 => 0x800700c061f4040a5c93080071040600404756803018010100d041c0700404034162f41970280700c0403429059cf601c03018010340c701c06004044c00d065c0001c03018550100d624c2001c0301809011c5401c03018011a00c701c037280600404031c0700c010109803416700007038060046803180728406004040340c7028070380600499035c0700c06724010100d7
  | 7, 1, 13 => 0x1caa0187d00404035c0001c061700101019601c030180403429159cb000c060040403410701c0e00404034162f5c075d8030180403429701c03019cb00404035c0703806004044c00d701c03018011a00c451c0700c010100d0589a701c03018010106517dc0a01cb7018040342970002001c06024040658003c006004040341060280700c0600530035c07018012640d030197
  | 7, 1, 14 => 0x7038061700101180700c040340c0a41671502001c0301809011c0700c062ec0403481701c030181c0340c0a5c0700c0600404035cd70002001c0e0180901182001c03018042202970000700c060a8041a582001c0301801030d2700007018010100d3d18072dc06004040349a7060030180101099035c2001c410180101016701c0e018012640d031c0700c06730010340c7
  | 7, 1, 15 => 0x800700c06010291a5c8f00c06238044c00d70002001c030180903180001c03018010109760800700c061f4041edc071b0030180101088701c6c00c060340c0a5c0756803004040341670800700c060040c3e1d0301d54018010100d767c0700c0600468031c0700c010340c058bd7028071b04c01801035c0700c06738010340c701c06004710340c065c03018010100d204107
  | 7, 2, 0 => 0x30b0012640d0418b001c03004040341670000700c061ec0d3998a10b006004040341073282001c03018c1011c0001c030185c0040c601c030b0012640d159c2001c0301801010f9701c03019cf0040d031c0008007104060040c601c030181d00404035c1800c06004710100d701d7600c2c00499035c071a80600404034f9701c0e018011c40d031c0001cf701804034296
  | 7, 2, 1 => 0x1c030181d0100d205c2000c061700101010701c6c00c06004041a5cb001cb7018010100d724c2001c03018d0011c071b04c018010340c700c065bc010100d041c2001c0301801010fd701c4c00c01010b6059c2000c2c0180101010701c06004040341917dc0a0800700c0619004701c0301801010ef031c2001c0301801030e3701c6a00c0600468031c071b806004040345f7
  | 7, 2, 2 => 0x1500700c010100d205c0e018010101c034297150071b8060100d0a5c0001c03018b902404602803018010700d0a5c8f0800700c0101016701c0e018010100d17dc4c060030040403416700003350010100d17d80001cb70180403429601c030180403429291c0001d4e018010340c640c2001c0301801011c0a01c0301801034d2700007104060040901180700c06740010340c7
  | 7, 2, 3 => 0x1c03018010340c17dc2001d4800c0600404701c030180174404035cb015003350010100d701c03018d400468031c0700c06004041bc0c724c0700c0600404221c03018011680403410701d3800c060340c0a5c03018010100d0417d724c2001c0317001011c0700c06004711a00c73642001c03018040a5c2001c6a00c060240470000700c060100d11185401c060100d0a4197
  | 7, 2, 4 => 0x280700c060040d38dc03018011900403410700007018010108806580001c060340c0a419601c0374c0600404035c0700c01010b605810715007038060100d0a5c2001c030b0010101670002001c03018c101182001dd200c0600404701c0600404034e3065c0728472018010100d701d7600c6b00404035c2001c41018010109975681800c0600404035c030040403416040457
  | 7, 2, 5 => 0x2000c010101604180001c0e0180101088600007038060340c0a589301c03018010106970000700c060055003183c01c030180d03029700d0a018010100d041c070380600404034e3701cb70196f00404035c00284010100d058106028071e00301801035c0700c0600404035d470000a01c03018012218000800700c0616804601c030180101088059c0002807244060040d6
  | 7, 2, 6 => 0x1fc07018010100d065c2001c41018011c40470000700c061e80403580700c0600404035d8700c06004040341075dc0a01c030185a0100d701c6c16c0301801011c000800700c061900461500700c0600404221c5401c030180d03029701c03018010105e399c0775803018010340c701c03019d500404035c540800700c5c00404701c030180101068349c000600301804034296
  | 7, 2, 7 => 0x1c7800c060040d031c0700c060040403511701d7600c062ec04035c0001c03018012200c601dda00c010100d059c0700c060340c45029700007244060040d03180700c060100d0a4c6701c03005d90100d059c540800700c061f8047080030187d00404041c0700c0600404058697028030040403416041c003280700c06004886284061f4010100d041c0001c0600404064696
  | 7, 2, 8 => 0x1c03018010106838dc2000c060040422010701c030185a0100d031c2001c0301801010bd701c030040d0301676dcb001d07018010100d700003018bb0100d041803018010100d1581071500700c06004041a5c0700c061e804034f9701c030180412c0d0a5d7600c060040403410701c03018c323804035c071300301804034c670000703806004041a587f01c0e018010100d7
  | 7, 2, 9 => 0x1c03018012640d269c071b003018bb0340c701c03018640100d031c2001c06004040a419767c0700c060340c0a5c0001c03018010306961fc0700c060040d031c073dc2c018010100d7000030188e0100d2e980777403018010100d767c072440600404035c0001c030186803029600c010100d03016041cb001c03018df0100d701ce91300600404035c0777003018010100d7
  | 7, 2, 10 => 0x1d7600c010100d059c071a8030180101088701c6a00c060340c0a5c2001c9100c06004047028072dc010100d059c0700c06011300342970800703806004040a5c2001c030b001010997028071a84c01801035c2001c031f40101016701c0301801010691d1c0700c06004040708d701c91018010100d3d1c6c00c060040d0301070002001c03018041cd82001c03018010110f7
  | 7, 2, 11 => 0x1c030041c0340c059c2001c03018b90040470002001c41018040a580700c063b87d0040472e02001c0301801011d1a01c03018010340c70800700c0101088059c0700dde018010340c70800700c061f001011c8f01c060040d030197000070187e0100d06582001c0301801010b27000071b8061f80403580700c010100d058567060030180116804035c072dc2c018010100d7
  | 7, 2, 12 => 0x1c6c130060100d0a5c0a0800700c060047b701c0301801010991a5c0001c6c00c060240460000700c700180101182001c4c00c060040c701c6a00c06004041a5c8f01c0e018010340c701c030185a0100d3e5c071a84c018010340c700007038061f804035807018010100d0a4bc7018010100d05819041c2001c06004041ec1970800700c060040c0a5c000bc03018010100d6
  | 7, 2, 13 => 0x700c061f80d03193800c060040d03010701ddf00c0600404035cd90800301801010107000073dc010100d05982f00c0600404034f970002001c380180101180e018010100d0581070800703806004041edc2001c030040405869701c4c00c060108d0a5c070b0060040d03019701c03018011c404221c0a01c03004042d816701c6c00c010340c059c0001c03019b90040c6
  | 7, 2, 14 => 0x5d81800c0600404035c03018010340c0581070800700c060047b031c0700c0600404035aa70800700c0630c01031c0000c06004042d810601cf70187d00404035c0700c067800136c047210030b00600404035c0a01c0301804034a47000060040d0301904180700c720180136c047060030b00600404035c070382c018010340c701c4c00c0600409011c5401c6c00c010340c7
  | 7, 2, 15 => 0x280700c0600408035c07130031c8710100d70002001c030180402d80001c060040423419623c0700c0600468031c0700c0600404035e170000e018010340c04180701801010080341970f003018010340c041c0001cb70040403416601c06004041ec0d2f1c071b806004040200d75d88400c0600404035c0700c060100d0a45f701c03004042d80c059c0700c0600471010697
  | 7, 3, 0 => 0x703806004042359a101c03018010340c701d3800c010340c059c0700c060040d0311b70009301c03018090118d90800700c0101016701cb70187d00404035c0703806004040200d70000700c06004a50319e201c03018010100d7150070040403416065c0700c060108d0a4107150071b8010100d059c03018012640d04045715003018010340c041db00800700c06004047
  | 7, 3, 1 => 0x1c0630c010100d065c0700c06004042b00c700c060040412c0d041c0001c010340c05819601c030b00600468031c7f01cbe018010100d740403018a200404035c5401c0e004040341672c00700d6f00404035c00000070180901019500007130060049803580700c062ec0412c0d701d070b00600404035ce900c06004040341070800700c0600404399c0700c0101099034567
  | 7, 3, 2 => 0x1c031c8710100d041c2001c030195d0040470005401c030180901180000c060046803010601c061f4010340c065c00060030040403416600007038010340c05980a00c06004990341070000700c060048d03180000007038060240450f00700c010340c059c0001c03018042202960002001c030182a011806004042640d06410723c0700c0600404189c8f0800700c06024047
  | 7, 3, 3 => 0x60030187d00404035c07038061f4010340c70800700c2c01809011da901c030185a0100d700c060100d0a4102e9c0700c0600404035e470000700c060100d29185401c03018430100d701c0301801010680a5c030180178c0403410701c03018010340c605c0e018010109903410748c2001c0301801011c071b04c1ac010100d71500700c010340c059c070380630c010100d7
  | 7, 3, 4 => 0x6940700c010100d059c6a00c060040d03010701c03018010100d795c0300404034162f410701c034402c01801011c07018010100d588197018011c40403419041c0301801011300341070800700c06004042e9d9f01c03018010108d701c4c1e00600404035c0001c03018040a4696080071042c01801011c0700c010340c4501670000001c03018090314071300301801010687
  | 7, 3, 5 => 0x6b8070380600404035c0000c061700101010601c037a00600404035c07038060040403562701c03004040341679dc0e018011c404034107000070e80600404035800080030180901010601c0301801010683bdc6c00c060100d0a410700c06004990340c041c03018010100d041e676b807018010100d065c2001c410185c00404701c030040412c0d059da901c03018640100d7
  | 7, 3, 6 => 0x3282001c0600404065c0a01c1b018010100d701c030101c03429059c0700c0600404034e671b04c018010100d041c0700de9018010340c723c070180403429065c0a01cb7018012640d701c6c130062ec04035c0001c03018010106d601cf70180101130035c0a01c4c00c061680d767c0700c010340c059c07130030187d1ec0d7000540800e0180101180001c0300468030166
  | 7, 3, 7 => 0x1c6a00c010340c059c2001c06004040301970009301c031700101188f01c0e0180403429701c6a130060100d0a5c0001c6a00c060240466b80700c060040d031c0001c0301801010c4601c03004044c00d059c2001c036ec0600404701c78018010100d041c0a01c4c00c061900d700c06004710340c041c0700c061f4011a00c701c6c00c010100d17dc0700c06004041a0107
  | 7, 3, 8 => 0x2001c410040405980700c0600404035b872c00700c061f804035c2001c03390060040c701c4c00c061680d031c03018010340c0409a701c2c0180403429065c0700c2c018012600d70002001c030240405980700c060040d031b470282001c0301801031c0700dea018010100d70000700c060100d31980768c03018010100d73282001c0e01801011c2001c4c00c06010297
  | 7, 3, 9 => 0x60100d0a4190418ca0800700c060040c701c0e0b0060100d0a5c2001c030187d024047080074e00301801011c0a00c72018010700d700c0600404034d2041c8f01c030180101088723c0700c060340c0a5c0700c060048e1a00c7150071b0030100d0a5c03018010100d0405f701c030187d1ec0d041c0a01c0301804234297080070380600404031c0700c727a4010100d7
  | 7, 3, 10 => 0xe018040342904180002803018640700d601c06004040340c2f1c000800700c721c40460000700c060040405d82001cce00c0600404701ca1018010100d059c07130780185a0100d701c03018010100d2e9c071b003018040344470005401c031700101182001c410187d00404703872018010101c035c071b04c004040341670000700c064240d0a580a01c0301801024047
  | 7, 3, 11 => 0x1c030185c00404221c0739006004040341970280700c721c404035c2001c41018010108870803c01c0301801011deb01c03018010100d7150030180403429041c000f00e018010100d623c0700c06004041a5c0700c2c0180101088701c030b0060340c0a5cca01c030180102404701c03018042340c0a5c2001c030b05c0040470800700c0602404221c5401c6c130010100d7
  | 7, 3, 12 => 0x24c2001c4701801011c0001ca1018010340c61e003018010100d041c2001c03018040a56270280700c0600404085c0000c0600404220106000030180d0302904180001c030180101065602803018040700d0a5c0700c010100d0585f70000700c01010d8059800244060040403410600c0600404034e3041da101c030180403429701c030180102404031c0001c1b018010100d6
  | 7, 3, 13 => 0x5002001c0301801031c0713006004040351b701c030180425c29589c0700c061700101069701c6e018010100d031c2001d8c00c0600404701c03018040200d0a5c2001c410180101069700c06004040700d269d010800700c060040470000700dca0180103180700c2c018010106970800700c06024041a5c0001c040342905819601c0e3900600404035c0700c0600404034f27
  | 7, 3, 14 => 0x1c0e0187d0100d0a5c5400cd4004040345f701dee00c0600404035c00080071e0060040461b003018bb0100d041c0700c0600404035ed70800700c0600404709c0700c0600404035ec71fc03018010100d041c07130ce00c060040470280700c060040d031c4c00c0600404034cd71b04c0600600404035c070187d0100d0a419700007038040342905980700c721c4040340c7
  | 7, 3, 15 => 0x7118060040403582001c72018010101971a8030180403429041c0700c0630c040342976c0075f00600404035c002e00700c060040460280700c06004041a1c0001c0339001034e360000700c010108805980001c030187c0040460000700c0d03029059807018010340c34819701c0357806004041a5c0001c0301801010b265000700c0600409011c0700c0610c010100d7
  | 7, 4, 0 => 0x1c061f4041ec0d065c2001c0e1c80600404701c3800c06004041a5c0700c061f40101088701c030187d0340c0a5ca1018010100d0a41070002001c030187d1ed80001c0600404034c0601c0e018010340c349cd90800710406004047000070b40600404035807130030b0012640d701ca10180101099035cd90800700c060240474040700c0600530035c0a01c78018010100d7
  | 7, 4, 1 => 0x280700c060040d3e5c2001c03018010114a701c0e0187d0107b035c6c00c010100d05810701c037a4060100d0a5c0001c03018013bc0c601c03018550100d269c0700c060040d031c370280700c061f47b035c6a130060040403410701c035fc0600404221d9f01c030100d0a41670000700c01010161a580001c030180101021623c030188e0100d031c2000c06004040a4107
  | 7, 4, 2 => 0x30187e0100d04190301c060040403419701c03019ef0040d031d0101c03018010100d70f00700c060040d349c071c80600404034bc70800700c0600404261c5401c6c00cbb0100d701c030180101068689c2001c031c8060040c701ca1018011c404035c0700c061f40101069755c0700c0600404035c2c018010100d06410702807018640100d065c07018010340c38c197
  | 7, 4, 3 => 0x1c03018010340c761d0301c0e018010100d708003018010107b041c0700c06004042206970f003018010100d269c0700c060100d6056270000001c030180402d40700c0600468030d2728406004041ec0d041c8f01c010100d0581970382c018010100d041c0a0800700c06010297028070380619004035c0700c2c0049903410701c0e018010340c38dc8f00c060040d030107
  | 7, 4, 4 => 0x23c073dc060040d031c2001c030180101156701c03018010100d7c5c030b0060040d0301072c00314c0600404035c0a01c03018640340c701c030185500404035c2001c4c00c010101673282001c03018040a5c8f01c0e0040403416701c030180136c04059c071a84c0040403416701c03019f00040d031c0001c03018011bc0c60008a018010100d04182001c03018010109a7
  | 7, 4, 5 => 0x7120060040403580023c0700c060240463282001c2401801011c0761003018010100d701c0301801010682b1c001fc2000c0600404640c0700c060040d031c2001c06004090101970f00700c060040d38dc0700c0600404034f4700c06004040351b041c0700c0630c8e0340c76840700c062ec04035c2001c030180403029701c2c0040403416065c0700c01010d8058bd7
  | 7, 4, 6 => 0xc06004040200d041c000800700c0627004601c0300404070b6059c0001c061900403419601df200c060040d031c0001c030180136c0c6080070380600409011c0700c060a801010697000010100d058190418000280700c061680d601c030180403429115c2001d5a00c0600404701c0e0b0010100d059c0700c0600468030e3723c0700c010340c059d8201c03018010100d7
  | 7, 4, 7 => 0x703806190040358000800710406024046150030040403416041c0700c2c0040d0301670000700c2c0180901185401c061f8040341970187d0040403419041c00038010100d05810600007284060100d0a585401c6e0187e0100d75002001c030189c011c2001c030b0060048872c02001c0301801011c0000c06004042341060000700c017640d0598d901c0301801010887
  | 7, 4, 8 => 0x2803004040700d059c07018010100d2f41970000000c060240404140001c030180425c2963640700c06004041a5c5401c0e0187e0100d7038061f4010100d041da101c030040403416701c030040d03016159c2001c03018010108170000700c061680d03180001c410185c0040461a84c0600600404035c0700c010100d0591b75002001c03018040a5c2001c03018010240c7
  | 7, 4, 9 => 0x1c030b00600404051c5401c030187e0340c700c061f4010340c041c0713003018f50100d701c0e018010100d2f5c0700c010100803416700007130060044b03580700c06004040349a701c031c806004041a1d0101c03018640100d70000700c061900d031803018c30040403410701c037cc0600404035cb80800700c060040c701c03390060100d0a5c0000c010340c058106
  | 7, 4, 10 => 0x1c0e1f4010100d059cd9080070d8060040475c80700c0600404035c0a01c030b0012640d701c4c00c0600404219da901c03018010340c701c030187d00404179c0700c060040405056700007018010100d2fd80700c06005f50100d701c2c004042640d065df401c03018010100d701c03018b300404035c071f4010100d0581970002001c030b00126580700c0600404035af7
  | 7, 4, 11 => 0x2c00700c0600404035c5400cd4004040200d701c03018010100d7d9c0001c01010b605819601c6c00c06004041b5c07018010340c0a41971a8030040403416041c0700cc300404034167000073c0060040403580700c060047136c04701c03018010100d6cddae00c060040403410701c0e0b00101099035c000000700c0901016500c060040403562041c0a01c9100c060040d7
  | 7, 4, 12 => 0x7338030180101180000c0600404034cd60006c060060040403580724403018010340c723c030180403429041c0700c067bc040342970000703801010b605981800c06004040342970bc0700c0600404035c07038060040d03029701c4c00c06004042d9c0700df7018010100d702807018011ec0d065c0700c7d0040d030167130030185a0100d041c0001c030187d024046
  | 7, 4, 13 => 0x1c0630c010340c065c0001c03004b603016601c0301804034293e5c2000c060040403010702803018010700d059c077e403018010100d70000710406004042219730800700c0600404728406004040340c041c0001c030b05c0040460000700c060240422180a01c0e018011ec0d701c037a4010100d059c0700c061e8010100d73282000c0600404041df801c03018010100d7
  | 7, 4, 14 => 0x1c030b0060044b035c0700c06190040349a701c0e018c30040d031c0700c06004042d81076c0071b80600404035dbd01c03018010100d70000700c06024041a58077e803018010100d701c4c00c5a0100d059c072842c018010100d70282001c0300404059c0001c030040434c16623c073dc060100d0a5c030b0060100d0a410703806004040700d059c07018011ec0d030197
  | 7, 4, 15 => 0x1c4c00c0600468031c000800700c062ec0464040a00c060041c035cca0800700c010101670800700c0600404159c075d8030180112c0d767c0700c01010b6059c0001c0301804034cf60000700c012640d15982001d7600c0600404701c03018011a00c0a5c0001c41018010106960f0071300301801035c1800c06004041ec0d701c0e018011ec0d031db001c0600404034197
  | 7, 5, 0 => 0x1c03019fb00404035c0700c06004683bc0c701c0e018010100d399c0700c060101c2342970000700c0630c0d34980a01c03018bb0100d7374072440600404035c2001c03004040301670000700c06004ac031807568030185a0100d70000e018010700d03182001c03018010107376c0070380600404035c0001c03018db010296150070e80600404035c07018010100d398197
  | 7, 5, 1 => 0x2c00700c0619004035c2001c4c00c06024047000d901c030180901182001c410180101029701c06574010100d065c0776803018010100d701c030187e0100d17ddb001c03018010340c701c030b00600530035c2001c6c00c060040c701c030040403416115c0700c06288010340c7000de018010100d04180339006004040341070800700d5e01801011c0700c06004040357d7
  | 7, 5, 2 => 0x7f82001c0301801011c03018017f40403410701c912b40600404035c0700c060046803010701c0e0195d00404035c0700c062ec040340c701c4c00c0617001011c0700d0a018010100d701c03018010100d7f1c0001ca1004040341661301800c0616804035c2001c3800c0600404701c03018010340c399c93080070180101019701c03018010340c76dc0000c0403429058106
  | 7, 5, 3 => 0x800710406004041edda901c030180403429701c030195d0040d031c070380600404034ba701c03390010100d059c0a01c03018f50100d701ca10187d00404035c2001c060040405819724c2001c0e01801011d400800700c0101016700c061f40403429041c0a01c030186b0040d701c031c8710101c035c07018010100d064ba77fc0700c0600404035c0700c0621c01010887
  | 7, 5, 4 => 0x1c03018010340c2e9c0700c061ac010340c7080031c80600404041c0a00c06004710700d701c03018010100d159c930800700c060040c7080074e00301801031c2001c032240600404701c9600c0600404221d800800700c0600404701cf7018010100d031ca11c8060040403410700c060040d030d2041c2001c035fc0600404701c030187d2887b035c2001c0e01801010167
  | 7, 5, 5 => 0x803c01c0301801031c0700c06004040360270003c038060040d031807018010100d058bc71500700c0600404195c8f00c0623804034ba702803018010700d269c0001c060108d0a419600c061f4041ec0d041c2001c030180103016701c0380406004db011c076ec06004040341970002001c060040c06580700c061f47b034e6703806004710101c035e000800700c06004047
  | 7, 5, 6 => 0x2803018640100d041c03018010340c38c10700007038060108d0a580001c060040901019601d7600c0620804035c540800700c060040c701ce4018010340c065c07039bb018010100d700c0600404034f9041c0a01c0301801010b670002001c0e0180103180a01c4c00c0603429701c030187d00530035c0a01c060040d0301970006a06006004040358072dc06004040340c7
  | 7, 5, 7 => 0x1c036ec060040d031c075a803018010100d7028074e00301801035c071b0030180101068740c03018010100d041c0001c0e0180102404601c0301801010880a5c2001ce900c0600404701c030b006004db011c0001c030181d0100d60800700c060a801011c07038e4018010340c700c060040403410445c0700c0610c040345f702807038060040d031c0713003018010349a7
  | 7, 5, 8 => 0x2807018010100d2adc0001c030b00600488601c0301801010b6031c0001c030188d030296000071c8710100d065807130030180101088701c4c00c060340c0a5da101c030191f0100d70800700c060040412dc8f00c010100d05810701c48018010100d2e9c0700e03018010340c700007018010340c2f180713091018010100d715003350010100d031c0700def00404034167
  | 7, 5, 9 => 0x1c3a00c0600404035c0700c06004040a469700007038721c40403580700c53018010340c706003018010100d031c0700c010100d058f9701c03018011ec0d269c0001c03018010240c60282001c0301801265cb002803018010700d701c030180d03029605c3c01c06004040341970000001c410180901140001c0301801010866080070180101099065c0700c0600404034a47
  | 7, 5, 10 => 0x1c060100d0a562065c0001c030180101117667c0700c060108d0a5c00038060101c03429601c4c00c06004041a5c8f01cf7004040341672c00700c0600408035c3c01c0e018010100d701d7600c0616804035c030b0010100d05810715007018010100d301c000f003018010351460280700c640100d059c070180101068030197080070380600404265c00028030181c034296
  | 7, 5, 11 => 0x40407018010100d065c2001c06004710101970800700c06004044c1c0703806004041a00c70800716c0301801011c0a01c03018df0100d7000030185a0100d04180001c6e018010340c6028072dc0619004035c5401c6c00c7e0100d700003018010700d26980700c0630c0d03029701c0301801010863e5c002e00700c060040c60280700c0600468031c2000c0600409010107
  | 7, 5, 12 => 0x20401c03018010100d7080071b003018040a5c0700c062880403429701c0e0180403429589c2001c03018012640c701c030180d03029041c0700c2c1c006004047080071a80301801031c2001c0300404058bd701c91018010100d041c0001c031c8710340c6
  | 8, 0, 0 => 0x700c06004044c00d70000700c060101c034297150071a803018010100d80000703806004042640d70019f01c03018010340c70000001c03018011a00c60000a01c03018012640d70000701801010990341970000700c060040412c0d70000700c060040d031147000073a403018010100d767c0700c06004040341680005401c03018010340c70000006003018010100d60000001c0e018010340c60003c01c03018010340c7
  | 8, 0, 1 => 0x67c0700c06004042640d801c03018010100d030d2801c4c00c06004040342986c08f01c03018010100d80000001c030185c0040460000700c0673c010100d701c6c00c06004040348180000008007104060040460000703806004710100d7000000800700c06024046000071b0030180403429701d8c1a803018010100d80000700c06004990340c7000071a803018010340c70000700c010100d058bd700007018011c404034197
  | 8, 0, 2 => 0x1c91018010100d623c071b003018010100d80005401c03018040342970000001c0e018040342962c05401c03018010100d823c0700c0600404034ba86b0071a803018010100d80000001c060100d0a419601c4c00c06004041ec0d801c03018010100d0a410801c03018010100d030e380000700c06004040345f767c0700c06004710100d80000700c06350010340c70000700c06004710340c7000071b04c018010100d7
  | 8, 0, 3 => 0x6c00c0600404034107000071b003018bb0100d701c030187d00404034e6801d761b003018010100d80019f01c03018040342970000001c03018010106960007f01c03018010100d701d5a1a803018010100d801c6c00c2c018010100d801c030187d288010100d80000700c010100d059db7000071e003018010100d701c03018010107b03410801c030b006004040700d80000001c03018010108860000001c030180d030296
  | 8, 0, 4 => 0x70b00600404034197000071b0030040403416701c030187d004040700d80280700c06004040342981508f01c03018010100d80000001c03019b90040460002001c4c00c060040470008f01c0e018010100d7000071a84c018010100d70002001c030180101029701c030b053018010100d80000700c010101c0341670000700dde018010100d70008f01c0600404034197000071a8030180403429701c036ec2c018010100d8
  | 8, 0, 5 => 0x280700c06004041ec0d801c036ec061f4010100d801c4c00c06004040340c800000038060040403410601c03018010100d03029800003018010100d0581070002001c03018010107b71500700c2c018010100d800000018010100d064106000070382c018010100d74048f01c03018010100d801c6c00c061f4010100d80008f01c03018010340c70005401c6c00c010100d70000001c030187e0100d60280713003018010100d8
  | 8, 0, 6 => 0x1c6c00c060040412c0d80005401c030040403416701c03018010100d030108000070187d004040341970000001c0e004040341660000001c03018010108d60000700c06004040200d767c0700c2c018010100d80000001c010100d05819623c071a803018010100d80000000c060040d0301060000a00c06004040700d7001a101c03018010100d70000700c06004040351b70005400c06004040341070000700c2c018010340c7
  | 8, 0, 7 => 0x700c060040403562700003018011c4040341070000700de9018010100d70019f01c03004040341674040700c061f4010100d80000700c061f4010340c70000301801010990341070006a00c06004040341070000700c0630c010100d70000001c030040d0301661500700c061f4010100d8000000000700c0602404501c4c00c0600404034f9800007038061f4010100d76b08f01c03018010100d801c6a00c2c018010100d8
  | 8, 0, 8 => 0x280700c06004040340c86a40713003018010100d80000700c2c0180403429701c031c806004040341082c00700c2c018010100d80002001c03018010100c7000ca0800700c060040470008f01c030180403429701c6a00c061f4010100d800007130030185a0100d70000a0800700c0600404701c4c00c72018010100d8000071a803004040341670000700c060048e0340c7001ae01c03018010100d767c0700c061f4010100d8
  | 8, 0, 9 => 0x280700c72018010100d80008f00c06004040341070000700c067bc010100d70002001c031c8060040470000700c060040d030d2723c0700c2c018010100d81500700c06004040345f80000700c061f4040342970000001c030100d0a416601d5a00c061f4010100d80000700ce4018010100d7001400800700c060040470000001c03728060040460000001ca1018010100d60000000c060100d0a41060000700c0600404034457
  | 8, 0, 10 => 0x1c4c00c061ac010100d8684071b003018010100d801c03018010101c0342980000001c030180136c0466a40a01c03018010100d80008f01c03004040341670010301c03018010100d701c031c806004040340c80008f01cf7018010100d7000030b006004040341070000a01c03018640100d70000700c060040d030e3701c030b006004040345680000700c0600404034f9701d7600c2c018010100d80000700c061f4041ec0d7
  | 8, 0, 11 => 0x703806004040342970000700c2c004042640d70000700c7d004040341676845401c03018010100d800007018010100d0a41970000700c0600404034bd7001a901c03018010100d70005401c030187e0100d7000030187d004040341070000001c03018640100d60000000c010100d05810601c030b0061f4010100d80000001c030185a0100d60002001c03018010240470000700c2c0040403416723c0700c061f4010100d8
  | 8, 0, 12 => 0x3806004040700d60000002803018010700d667c0700c060040403429801c03018010100d0581080000703806004041ec0d70000a01c03018011ec0d70000713003018010340c700007018010107b0341970000001c03004042d81660000700c060040d03029723c0700c06004044c00d81500713003018010100d81500700c06004040200d80000724403018010100d70000a01c4c00c060040d701c4c00c0600404034168
  | 8, 0, 13 => 0x8007018010101960000700c0600404034ba7000930800700c0600404701c03018010109903410801c6c00c06004040340c80000700c06574010100d701c4c00c06004710100d80000700c0600404034e67028071b003018010100d867c0700c06004041ec0d801c4c00c06004042640d8001b001c03018010100d70002001c6c00c060040470000700c060040d0301070000700c060047b0340c70000700c0630c010340c7
  | 8, 0, 14 => 0x1c03018010100d0301680000001c030180423429600007130030180403429700007018010100d0301970000001c0600404034bc60000700dbb018010100d7000000800700c060040c61500a01c03018010100d80000a01c0e018010100d701d5a13003018010100d8000540800700c060040470280700c060040403416800000080070380600404601c03018011c4040341080000a01c06004040341970002001c0301801010167
  | 8, 0, 15 => 0x28071a803018010100d80003c01c03018010100d70002001c03018010109970000700c060100d0a41070002001c6a00c060040470000001c031c8710100d601c03018010100d03114801c031c806004040700d8000074e003018010100d71500700c06004040340c80000703806004040340c70000001c03018010240460000700c060100d0a58170000700ce4018010340c74040a01c03018010100d80000a01c03018010340c7
  | 8, 1, 0 => 0x71c806004040341970280700c06004040349a80000001c78018010100d60000001c030180101068623c0713003018010100d80280700c06004710100d80000023c030188e0100d601c6a00c06004040340c80000763003018010100d70010101c03018010100d70002001c03018011c404701c4c00c060045a0100d80000700c060100d0a562767c0700c06004040340c80000700c06004041a00c70280700c06004042640d8
  | 8, 1, 1 => 0x3018010107b03410701c030b006004040341080000a01c03018040342972c00a01c03018010100d80000700c06004042600d70000700c72018010340c7001ac01c03018010100d7000000800700c060102960004c00c060040403410701d7613003018010100d800003018010100d0a41070000703872018010100d70000001c030187d1ec0d601c03018d4004040340c801c4c00c2c018010100d801c03018011c4040340c8
  | 8, 1, 2 => 0x23c0a01c03018010100d80280700c06004640100d80008f0800700c0600404701c030187d004040341080004c06003018010100d70000700c06004040348170000700c010100d058107000b001c03018010100d700003018010100d041b470000756803018010100d70280700c065bc010100d801c4c00c061f4010100d80000700c060100d03029700007130030040403416767c0700c72018010100d80000700c06004040349a7
  | 8, 1, 3 => 0x2001c030187d0040470000a01c030040403416701c03018010101c03416800003018010100d030107000000800700c0101016601c030b006004040340c80000a00c06004040341076c05401c03018010100d823c0700c06004040340c80000008003018010101060280700c2c018010100d80000028406004040341060002001c030185c0040470002001c030b0060040470000001c030b0012640d600003018010100d040457
  | 8, 1, 4 => 0x7018010100d05819701c0301801238040340c80002001c030180101069701d8c1b003018010100d801c030187d004040340c8000071b003018010340c70000700c010100d0301670000700c060041c0340c7150071b003018010100d80002001c03018010108870000001c03018bb0100d60000700c06004040345670280700c061f4010100d8000075d803018010100d70000a01cb7018010100d700003018010100d041c37
  | 8, 1, 5 => 0x700c060040d0301670000001c0301801010b660000001c060040d03019601c03018011c4040700d80005401c0e018010100d70000015003350010100d6000031c80600404034107000074e003018010340c7000d90800700c060040470000703806004040341670005401c06004040341970005401c6e018010100d7
  | 9, 0, 0 => 0x67c0700c0600404035c0001c03018010340c61500700c0600404035c0001c0e018010100d601c03018010100d059c0001c060040403419601c6c00c0600404035c0700c06004040700d701c031c80600404035c0700c06004040340c70280700c0600404035c000800700c0600404601c03018010100d041c0700c06004041ec0d701c4c00c0600404035c0700c0600404034297
  | 9, 0, 1 => 0x700c060048e0100d701c030187d00404035c0001c030040403416600003018010100d04180700c2c018010100d723c0700c0600404035c0001c030180403429601c03018d400404035c0700c06004710100d701c030180101099035c071a803018010100d7
  | 10, 0, 0 => 0x1c03018010100d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff000480000f0ff55fc525e28a00f300336005f75cc0cf0c7a93bd75ff00aaffffe0000f0ff5503a921d7500f300fbf81dfc0c80cd007a923d75
  | 0, 1 => 0xff0cffc48ffa47fff00aa000480000aacacc376707b2c33f30f3856c428aff0cffcc9ffa4ffffffffc7adbbd7500f300336005b00cc0cf0c4001a000
  | 0, 2 => 0x8c08e007a923d750f00aa03ada1d75c30c5ac4049a000abcace376787b2c00ff55000007b2cf0ff5534ca2665900f3003b7005b80000000fffb7ffff
  | 0, 3 => 0xf0ff553c524628a00f30033e925f7500f300fbf81dff5cc0cf0000000000ff00aaffffe428acc0cf038524428a00ff5500001ffffff0cfa000480000
  | 0, 4 => 0xff00aaffffe00820f00aac3adb9d75ff00aaffffe0013ff00aaf7efa0000ff0cffc48fba47dffffff3c56c628aaacacc3f7747baeffffff376787b2c
  | 0, 5 => 0xffffff00048428a33000fc3aed9d4aff0cfac4049a000fcfff5fffb7ffffff00aac89cf84d300f300fbf87dfd3ff0cff0407e203ffaffdd37ef27f7d
  | 0, 6 => 0xff0cfacc9ffa475ff00aaffff80000ff0cfa376782000ff00aa3f77c000000f305c8987dfff00ff5500001fbaeff00aa376781900eecefc3f7747bae
  | 0, 7 => 0xf30033e825f5100f3003b7045b8200ff5500001ffecffffff3856c428aff0cffc48dba475ff00aaffffe1d75000000fbf819d75ff00aafffff84d3
  | 0, 8 => 0xff00aaff77c0000ff00aac3ac99d40000000c7a93bd75ff0cff0407e200a00f300fbf93dff500f30004036203fff00aa37678000000f3003b7245b8a
  | 0, 9 => 0xf305336005b8a00f300336065b1300ff5500001ff7dff0cfafffffbd75cc0cf0c7a93a000ffffff07ada3d75aafbcc376767b3fff00aaffffe203f
  | 0, 10 => 0xff00aac814d808203000a00048000000f300fbfa5dfcafffffffc56de28afcfff500000000033f30ff0cebc65900f3053bfb65fff00f305336005b08
  | 0, 11 => 0x3a921d75bbcacf3767c7b2eff00aafffff8451f0ff55344206208ffffff376786208000000fbf819d40cc0cf00f31439a6000000336001900
  | 0, 12 => 0xff00aac08cb845100f300336005b24aacacc37ef27f7d00f300c3a819d40ff00aaffffe0451aacacc376767b3ff0ff55fcda7e6db00f300336005b80
  | 0, 13 => 0xbafbcd3f7747baeff00aafc56c0000aacacc376707f7dfffffffffffe28af00c50fc525a000fff3aafffffdfc0000000c898784d3bbfbcf3f77c7bae
  | 0, 14 => 0xaf08ea37efa3d75fffffffffffffffff00aafffff9d40000000c81058082ff0cff04078202cf0ff55fffa5ffca00f300f8501c280fcfff5376307b2c
  | 0, 15 => 0xffffffc4049a00000f300f8501c280ccfff0fff93fff5ccfff0376107b24000000c3a819d4000f305fbf81dfca000000c3a939d75ff00aafffff9d40
  | 1, 0 => 0xccfff0fff91ffe4aafbcd376707bae000000c898784d3ffffff000480000ff00aaffffe000a00f300fbf81dfc0000000000001d7500000037eb27f7d
  | 1, 1 => 0xfffffffbfc9dfc000f300000000000ffceff3767e7b3ffffffa00048000000ff5500000428aff00aafffffe28afcfff5f7eb3ff7dcc0cf0072103924
  | 1, 2 => 0xeecefc376727b3dff0cfaffffe3924ff00aafffffffff00f305fbf81dfffffffffff77dfbaeff0cfac7adbbd75ff0cfafffffa000ffffff3f77c7bae
  | 1, 3 => 0xff0cff0407e2035000000000060013ff00aafffff808200f300fbf805b00ff0cfa3767e393500000038524428ac00c50c4001a000cc00a0c7a939d40
  | 1, 4 => 0xcc0cf0cfb97bdf7bbcacf3767c7b2ebbfbcf376787b2cff0cff0405a203533f30ff8defc6dbccfff0000000000ff00aafffffffffffffff3767a7b3d
  | 1, 5 => 0xffffff0725a3935ccfff0376107b24ff0cfa000480000b0fb453c524628a00ff5500001bd75ff00aafffda0000bbfbcf3c56c628affffff37efa7f7d
  | 1, 6 => 0xff00aac7ada0000afcaee37efa7f7dfffffff7edbff75afcaee37efa7f7d00f300fff93fff5000000c08838451fffffffc56de28afffffffffffffff
  | 1, 7 => 0xff5500001dfc0ff00aac404800000c00a003a921d7500ff5500000000000f300fbf81c28000000004036203fccfff0f7e93ff75ffffff3f77c7bae
  | 1, 8 => 0x376367b3fff0cfa0407e2035ffcefe3767e7b3dcc0cf007212393533f30ffbfeddfcaff0cff0407e200a00f300f3e81df4000ff5500001e28a
  | 1, 9 => 0xff0cff0406c200aff0cfa376783924000000fffb7bd750000003f7347bae000000fffb7fffffffffff7efbff7dafcaee37efa7f7dff00aafffff84c0
  | 1, 10 => 0xaacacc3fff67fffff0cfac7adba000cc0cf0cfb97bdf7f0ff55000000000afcaee376787b2c00f30038500428000f300fbf83dfd100f300fb701db80
  | 1, 11 => 0xf300fbf81dfc0ff00aafffffdfc0fffffffffffa00000f300fbf83dfd1eecefc376707b2c0000000000184d3ffffffffff9ffecaecaec37ef27f7d
  | 1, 12 => 0xff55000019d4033000f0006c000aaacacc3f7767bbff3ff5ffc56de28a30f30538524428af3ff5f344686208ffffff376787b0800f305c8987c6db
  | 1, 13 => 0xf3003b7005b80eefffc376707b2cffffff00048000acc0cf0c7a91bd64000000c898384d1ff0cff0407e203ffff3aafffffc28000f300336005b00
  | 1, 14 => 0xff00aafbfc80000ffffff3856c428a00f300fbf819d4000f305000005fff00ff5500001a0000000003bfb65fffffffff376787f7dff00aafffffbd75
  | 1, 15 => 0xbbfbcf3f77c7bae00ff550000062bf000000081040082abcace376787b2cff00aa03ada1d75bbfbcf3b7485b8000f30500000428a33f30f304684208
  | 2, 0 => 0xff00aaffffe000000ff55c3a819d40afcaee07ada3d7500f300fbf85dfc2fffffff8549c280fffffafffffff75fffffffffdbfff5000000fbf801900
  | 2, 1 => 0xcc0cf0c7211b924ff00aaffffe3d7f33000fc89ef84dbffceff0725a3935aacacc376747b2ef0ff55fffb7ffffff0cffc7adbbd75aacedd376707b3f
  | 2, 2 => 0x113103c898f84d3ffffff3856c428aaafbcc3f7707bac33f30f000480000bbfbcf376787b2cbbfbce3f77c7bac000000fffb7fffffefffd376707b2c
  | 2, 3 => 0xf300fbf81c280ff00aa385480000aafbcd376707fffff00aaffffe0000000c5500000203fffffff38548428033f30f3b76c5b8affceff376787b2c
  | 2, 4 => 0xbbfbcf3f7787bacff0cff0407e202cff00aac7adbbd75bbfbcf3f77c628afffffffffffffecff00aaffffffff5ffcefe376787b2c33f30f336685b08
  | 2, 5 => 0xff00aa3856c428a00f30038524428affffff376787b2caacacc376727b3dffffff3767c7b2eff0cff3c57e62bfffffff000480000ffceff3767a7b3d
  | 2, 6 => 0xaecaec376707b2cfff3aa376785b00ff0cff0407a203dff00aac3ac80000bbfbcf07258392400f30033600420000ff5500001c280cc0cf0c3a819d40
  | 2, 7 => 0xbbcacf3f77c7baeaacacd376707b2ebbfbcf3f77c7baeb0fb45344206208ffffffc08cb845173f71ff856dc28a00f300fbf81dff5fff3afffffe428a
  | 2, 8 => 0xff5500000203f513513c810d808200ff55000001d75abcace37efa7f7dffffff376787baeffffff0407e62bfcc0cf0072103924ffffffffffe7b2c
  | 2, 9 => 0x33000f0816c008aff00aa3856c0000aacacc376707b3d00f300fbf81dfd3ffffffc814d8082000000008820451abcace3f77c7baefff3aaffffe5b00
  | 2, 10 => 0xffffff0006c000acc0cf0c7a923924113103c898d84c2ff00aaf85480000ffceff3767e7b2e000000fffb7fff5eecefc376707b2caafbcc3f7707bac
  | 2, 11 => 0xaacacc376707b2cf0ff55fcda7e6dbccfff0fff93fff5440430c898784d3aacacc376707b2cfffffaffffffff5aacacc376707baeff00aaf7ef99d40
  | 2, 12 => 0xfffffa376787b24ff00aa03ada0000000000c898184c0ff0cfaf7679a000ff00aa000480000cc0cf004012203500ff5500001ffcafaffdd3f7747bae
  | 2, 13 => 0xf0ff55c4001a000ff00aaffffe5fffaacacc37ef67f7f00f300fbf81dfc0ff00aafffffa000ffffffc7adba000ffffff3f7787bac00f300fbfb7dfff
  | 2, 14 => 0x3000ac89cf84d3fffffffffffffffbbcacf3767e7b3f00f300fbf85dfc2ffffffffffbfffdffffff00048000000ff5500001ffff3ff3af3856c428a
  | 2, 15 => 0xfcfff5ff735fbae000000c89878451000000fff93fff5ff00aafffec0000003100c898784d3ff00aa0407e203f8c08e0072103924503511c898784d3
  | 3, 0 => 0xff00aaffffe0035000000c89878082c0ff55c4001a000ff0cfafc56da000ffffffc89c984c0ffffff0405a2035ff0cff000480000fffffffffffff7d
  | 3, 1 => 0xbbf38a3f77c5b80000000c89879df700f300fbf81dfc0fffffffffffffcaff0cffc7affbd7faacacc376707f7d30f30538524428aaacacc376707b3f
  | 3, 2 => 0xff00aac7adb9d40fbffdf376787b2cfcfff5376307b2c00f300fbf81dfca00ff5500001fff533f30ff8dedc6caffffff376787b2cff00aaffffe62bf
  | 3, 3 => 0xffffffffffe0000ff0cfafffff9d40ffceff3767c7b2eff0cff0407c202effffff3b7485b80ffffffffffffbaeff00aa3856c0000ff0cff0407e203f
  | 3, 4 => 0xcc0cf0c7a93bd75ccfff0fff93ffc0ffffff03ada1d75f3ff5ffc56de28aff0cfaffffe2035bbfbcf000480000fffffffffffe28a00000007ab63d7f
  | 3, 5 => 0x33f30f3856c428affffffc3ac99d4033f30a3856c4280fffffffffffdfc0fcfff5fffb7ffca0f00aa03ada1d75fffffffffffbd75ccfff0fc501e280
  | 3, 6 => 0xcc0cf0000000000f3ff5f00048000000f300385004280000000fc525e28a33f30f385484280fffffffffffffff000000000001d75fffffffffedffca
  | 3, 7 => 0xffffffffffdffeefffffaffffffff5fffffffffff9d4000f300fbf804280fcfff5fffb7fffffffffff7ef9ff6caafbcc376707b2c0f00aa03ada1d75
  | 3, 8 => 0x12003503000a00048000000000000000428a000000fbf81dfc00f00aa032581924f0ff55fc525e28afffffffffffffca
  | 3, 9 => 0xccfff0c7a93bd7533f30ffbfc9dfc0000000000000000f0f305fc524428a03f30afbfc9dfc0faffdd376707b2cccfff0fff81ffc0ffffffc7adba000
  | 3, 10 => 0xc4001a000fff3aaffffe4280ccfff0fff93e28000000000024000af0ff55fc525e28affffffffffe6208cc0cf0c7ab7bd7ff0ff5538524428a
  | 3, 11 => 0xff0cfafffffa000fcfff5c7a93bd75ff00aaffffe0000ff0cfafbfc99d400f00aa000480000ff00aaffffe1d75cf0cfac7adbbd7533f30f3856c428a
  | 3, 12 => 0xc00a0000000000000000c3a819d400000003c53662bf33000f3856c428acc0cf0fff93fff5ffffffc7adb9d40000000000000035eefffcffff1ffec
  | 3, 13 => 0xccfff0fbf81dfc0fffffffffffffff00000000000203f03000a03ada1d75ffffffffffffffff0ff55fc537e2bffcfff5fc525e28afcfff5fffa5ffca
  | 3, 14 => 0xfcfff5fbf81dfc033000f0407e203fcc0cf0c7a93bd75ffffff000481d75fcfff5fffa5ffcafff3afffffe428a33000f0006c000a33f30f000480000
  | 3, 15 => 0xffffffffffffff5fffffff7679fb2ccc0cf0fffb7ffff00000500000000accfff0f8501c280ff00afffffe000afffffffbfc9c280fffffffffffc280
  | 4, 0 => 0xfffffffffdbfff5f3ff5ffc56de28a03000a3856c428afefffdff775fbaeffffffff779fbac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffaa8011430f0fc00fd001e800ffffffffe01ffffcc5cf0d7801fc30ffa000ffffe0000f0fc00a87ff03cfffff00fff81ffc0c85cc0d7001f820
  | 0, 1 => 0xff0007e003fffa000aa8000000aacacc77670fb2c33a30f287fe03cf0000ff001fe00ffffffffff801fc30ffff00ffe01ff00cc5cf0d7801fc30
  | 0, 2 => 0x8c48f057800fc300f03ff02ffe17ffc35f0fd57ffebcfabcbcf777fefbef005fff00001ff3cf0fc00fd18fe8c3ffff00fff81ffc0000000557feebcf
  | 0, 3 => 0xf0fc00fd001e800ffff00fffffffcffffffffff81ffffcc5cf0828011430ffa000ffffe03cfcc5cf082fff17ff005fff00001fffffffcf0aa8011430
  | 0, 4 => 0xffa000ffffe00c30f03ff02ffe17ffffa000ffffe0003ffa000ffe7000000000ff00070003cffffffff801fc30aacacc777fefbefffffffffe71ff3c
  | 0, 5 => 0xffffffaa80117ffcc5c0fd787ffc0ffffc00ff801e800fcfcf0ff801fc30ffa000aa98e00c3ffff00fff8fffc30000ff0007e003ffafeccff7fffbef
  | 0, 6 => 0xf0001fe0030ffa000ffff00000fffc00ffe71e800ffa000ffffe00000003ff0018e17ff005fff00001ff3cfffc00ffe71fc00eedefcf7fffffff
  | 0, 7 => 0xffff00fff8fffc3ffff00fff8fffc3005fff00001fffcffffffaafff17ff0000ff000000030ffa000ffffe03cffffffffff81ffffffa000ffffe00c3
  | 0, 8 => 0xffa000ffe700000fffc00ff801fc0000000055000e8000000000007e0000ffff00fffffffcfffff00aa87f140fffa000ffe700000ffff00fffffffcf
  | 0, 9 => 0xffff0fffe01ffcfffff00ffe0fff03005fff00001ff3cfffcf0ffffffc30cc5c00d7801e800ffffffff801fc30ffffccffe7fff2fffa000ffffe000f
  | 0, 10 => 0xffa000aa800000003030f007fe03cfffff00fffffffcfffffffff801fc30fcfcf0aa801143033a30f28670030c0003ff007fe17ffffff0fffe01ff0c
  | 0, 11 => 0x7fe03cfaacacf7767efb2fffa000ffffe0000f0fc00fd001e800fffc00ffe71e800fffc00fff81fc00cc5cf0d798ffcf3fffc00ffe01fc00
  | 0, 12 => 0xffa000aa8000000ffffffffe01ff3caacacc777fefbefffff00ff801fc00ffa000ffffe00c3aacacc7767efb2ff0fc00fd001e800ffff00ffe01ffc0
  | 0, 13 => 0xbaeacc7f670fb2cffa000ff8000000aacbff77670fffffffc00fffffe800f0fc00fd001e800ffff00fffffffc00000000018e00c3bbebcf7f7fefbef
  | 0, 14 => 0xafc8f077ffefc30ffffffffe71ff3cffa000ffffee8000000000000000000000ff00070003cffff00fff81ffc0f0fc00fd001e800fcfcf0ff801fc30
  | 0, 15 => 0xffffffff801fc30ffff00ff801fc00fffff0fff81fff0fffff0ffe01ff30cc5c00d7801fc00ffff0ffff81ffcfcc5c00d7801fc00fffc00ffffffc00
  | 1, 0 => 0xfffff0fff81fff0aacbcf77670fbef000000000000000fffcf0aa8011430ffa000ffffe000ffffc00fff81fc000003ff0000017ff000000557feebcf
  | 1, 1 => 0xfffffffff81fff0ffff00aa8011400aacaff7767efb3ffffff0aa8011430005fff0000117ffffa000ffffee800fcfcf0ff801fc30cc5cf0d7801fc30
  | 1, 2 => 0xaacafc77670fb3cfffcf0ffffffc30ffa000ffffee800fffffffff81ffffffffffffe71ff3cfffcf0ff801fc30fffc00fffffe800ffffffffe71ff3c
  | 1, 3 => 0xff0007e00300000000000e0003ffa000ffffe0000ffff00fff81ff00aac8f07767ef830000000007fe03cfc05c00d5001e800cc5c00d7801fc00
  | 1, 4 => 0xcc5cf0d7801fc30abcbcf777fefbefbbebcf7f670fb2c0000ff00000003033a30f287fe03cffffff0aa8011430ffa000ffffeebcfffffffffe71ff3c
  | 1, 5 => 0xffffffff801fc30fcfcf0ff801fc30fffc00aa8010000b0e8007d000e800005fff00001fc30ffa000fff800000bbebcf7f000f820ffffffffe71ff3c
  | 1, 6 => 0xffa000ff8000000afcbff77ffeffffffffffffe01ff30afcafc77ffeff3cffff00fff81ffc0000000000000000fffc00ff801e800ffffffff801fc30
  | 1, 7 => 0x5fff00001fff0ffa000ff80000000c00f0028001430005fff000011430fffc00fff81e8000000000007e000ffffff0ffe01ff30fffffffffffffff
  | 1, 8 => 0x5567eeb0f0000f00007e0030aacafc7767efb3c8848f057000f830ffff0ffffffffcf0000ff0007e0030ffff00ffe01ff00005fff00001fc30
  | 1, 9 => 0xff000000030fffcf0ffe71fc30000000557fee800000000557feebcf000000557fee800ffffffffe71ff3cafcbff77e70ff3cffa000ffffe00c0
  | 1, 10 => 0xaacacc777fefbeffffc00ff801e800cc5cf0d798ffcf3f0fc00a80010000afcbff77e70ff3c33a3002878003c0ffff00fff81ffc0ffff00ffe01ff00
  | 1, 11 => 0xffff00ff801fc00ffa000ffffeebc0ffffffffffffc30ffff00fff8fffc3eedefcf7e71ff3c0000000000000c3ffffffffff1fffcaecafc77e70ff3c
  | 1, 12 => 0x5fff00001fc3000000f0007e000faacacc777fefbeff3ff0ffd7ffebcf30a000280000000f3ff0ffd671eb0cffff00ffe71ff0000030f0018e03cf
  | 1, 13 => 0xbbeb007f780fbc0fffffcffe71ff3cffffffaa801143fcc5cf0d7801fc300000000018000c00000ff000000030fffc00fffffe800bbeb007f600fb00
  | 1, 14 => 0xffa000fff800000ffffffaa8011430ffff00fff81fc000003ff0000017ff005fff00001fc30000000007fe03cfffffffffe71ffffffa000ffffee800
  | 1, 15 => 0xbbeacc7f7fefb2c0003ff0000003ff0000000018e00c3aacacf7767efb2fffa000aaffe03cfbbebcf7f780fbe000030f0000003cf33a30f28670030c
  | 2, 0 => 0xffa000ff8000000cc5fffd7801fc30afcbff77800fc30ffff00fff81ffc0ffffffff801fc30fffff0fffffff30fffffffff81fff0fffc00fff81fc00
  | 2, 1 => 0xcc5cf0d7801fc30ffa000ffffe03cf00000f001fe00cfaacaff77000f830aacacc7767efb2ff0fc00fd001e800cc5cffd7801fc30aacaff77670fb3f
  | 2, 2 => 0x1121030818e00c333a3ff287fe03ffffffccffff1ffec33a30f280000000ffffcfffe71ff2cbbebcc7f7fefbec00000055000e800fefefcffe71ff3c
  | 2, 3 => 0xffff00fff81fc00ffa000aaf800000aacbff77670ffffffa000ffffe03cf0000ff00000003fffffffaaf8117f0ffff0ffffffffcfaacaff77670fb3c
  | 2, 4 => 0xbbebcf7f7f0fbec0000ff0007e003cffa000ff800e800bbe8007f7fee800ffffffffffffffcffa000ffffeebc0fffeccffe71fb2cffff0fffe71ff0c
  | 2, 5 => 0xffa000aaffe03cf33a300287fe03cffffffffffffffffaacacc7767efb2fffffffffe7fff3f0000ff007fe03ffffffffaa80117ffaacaff77670fb3c
  | 2, 6 => 0xaecafc77e70ff3cffff00ffe71ff000000ff00070003cffa000ff8000000bbebcf7f000f820fffc00ffe01e800005fff00001fc30cc5cf0d7801fc30
  | 2, 7 => 0xaacacf777fefbefaacacf77670fb2fbbebcf7f670fb2cb0e8007d000e800ffffffaa801143073b70fa87ff03cfffff00fff81ffcfffa30fffffe03cf
  | 2, 8 => 0x5fff00001143f5135038818f00c3005fff0000117ffabcbcf777fefbefffffffffe71ffff0003ff0007e03ff8848f057000f830fffffffffffff3c
  | 2, 9 => 0xf001fe00cfffa000aaffe0000aacaff77670fb3fffff00fff81ffc3ffffffaa80114300000000018e00c3abcbcf777fefbefffff00fffffff00
  | 2, 10 => 0xffffffaa87f143fcc5cf0d7801fc305535038898f04c3ffa000ff8000000aacacc7767efb2c000000557feebc0aacafc77670fb3cbbebcc7f7f0fbec
  | 2, 11 => 0xaacbcf77670fbeff0fc00fd18fe8c3fcfcf0ff801fc304414308098f04d3aacacc777fefbeffffff0ffffffff0aacacc77670fbeffffc00ffe71fc00
  | 2, 12 => 0xfffff0ffe71ff30ffa000aa80000000000000018000c0fffc00ffe71e800fffc00aa80114000000f0000000030005fff00001fff0fafeccff671fb2c
  | 2, 13 => 0xf0fc00fd001e800ffa000ffffe03cfaacacc777fefbefffff0ffff81ffcfffa000ffffee800fffc00ff801e800ffffffffff1fffcffff00fffffffcf
  | 2, 14 => 0x3030f007fe03cffffcf0ffffffc30aacacf7767efb2fffff00fff8fffc3ffffffffff1fffcffffffaafff17ff005fff00001fc303fa3ff2affe17ff
  | 2, 15 => 0xfcfcf0ff801fc300000000018e000000000055780ebc0ffa000fff8000005535008898f04c3ffa000aa87e000f8c48f057800fc305034008818f00c3
  | 3, 0 => 0xffa000ffffe000f0000000018e0000c05fffd5001fc30fffcf0ff801fc30ffffffaa98114f0ffffffaa80114300000ff000000030fffffffffffff3c
  | 3, 1 => 0xbbeb007f7fefbc00003ff0018e17ffffff00fffffffcfffff00fffffffc0cc5cffd7801fc30aacacc77670fbef30a000287fe03cfaacacc77670fb2f
  | 3, 2 => 0xfffc00ff801fc00fbffcfff671fb2cfffff0ffe01ff30ffff00fff81ffcf005fff00001fff077b70fa8fff07cffffcf0ffe71fc30ffa000ffffe03cf
  | 3, 3 => 0xfffffffffff1430fffcf0ffffffc30aacaff77670fb3c0000ff00070003cfffffffff81fff0fffffffffffff3cffa000aa80000000000f00007e0030
  | 3, 4 => 0xcc5cf0d7fffffffffff00fff81ffc0ffffffaa8011430f0fc0ffd07fe80fffa0f0ffffe0030bbebcf2a0001020ffffffffffffc30000000007fe03cf
  | 3, 5 => 0x33a30f280000000ffffffff801fc3033a300287fe03c0ffffffffffffff0fcfc00ff801fc000f00f002ffe1430ffffffffffffc30fffff0ff801fc30
  | 3, 6 => 0xf0000000030f3ff0fa80010000ffff00aaf8117c000000055000e80033a30f2878003c0fffffffff81fff00000000000003cffffffffff81fff0
  | 3, 7 => 0xffffffffff1fffcfffcf0ffffffc30ffffffffffffc30ffa300fff8003c0fffff0fff81fff0ffffffffe71ff3cffffccffe71ff2c0f03ff028001430
  | 3, 8 => 0x7fe03cf0000000007e000f00000f0007e000f0000000000003cf00000055780ebc00f03ff02e70173cf0ff0ffd001ebcfffffffffffffff0
  | 3, 9 => 0xfffff0ff801fc30ffff0ffff81ffc000030f0000003cff0a000fd0000000ffff0ffffffffcffafeccff671fb2cfffff0fff81fff0ffffffff801fc30
  | 3, 10 => 0x55000e800ffa300ffffe03c0fffc00fff81e8000000000007e000ff0fc00fd7ffebcffffc00fffffe800cc5cf0d787ffc3ff0fc00a80010000
  | 3, 11 => 0xfffcf0ffffffc30fcfcf0ff801fc30ffa30fffffe03cffffcf0fff81fc300f03ff028001430ffa0f0ffffe1430cf5fffd7801fc3033a000287fe0000
  | 3, 12 => 0xc00f002800143000000055000e800000000007fe03cf00000f007fe03cfcc5cf0d7f81fff0ffffffff801fc300000ff00000003ffffffcffff1fffc
  | 3, 13 => 0xfffff0fff81fff0fffff0ffffffff000000000000000f03030f007fe03cfffffffffffffc30f0fc00fd07fe80ffcfcf0ff801fc30fffff0fff81fff0
  | 3, 14 => 0xfcfcf0ff801fc3000000f0007e000fcc5fffd7801ffffffffffaa80117fffcfcf0ff801fc30ffa000ffffe000003030f007fe03cfffff0faa8011400
  | 3, 15 => 0xffffffffffffff0ffffffffe71ff3ccc5cf0d7801fc3000000f00000000ffcfcf0ff801fc30ffa00fffffe000ffffc00fff81e800ffffffffffffc30
  | 4, 0 => 0xffffffff801fc30f3ff0ffd001e80003030f007fe03cffefefcffe71ff3cffffffffe71ff3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 517 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 517 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 517 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 517 then wireAt i else 0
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
  | 4 => 3
  | 5 => 317
  | 6 => 3323
  | 7 => 4838
  | 8 => 1047
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa4f507e64feb9551112d40ce
  | 5, 0 => 0x2e2fcab82de7b5ce2be2c4b12a6c3ae0290a78bd28d7f3c0286327fd282516d227c4c28e276aa66c25c980b925024e4a24e1568724de99662418dc7f234c481222447a19208862b31fc72e0e1f75573a1d1463f81ce662801ba55cce1ad3b0681a8295241a41f4601a3c32851a22981619b23283194a59381440438413ba782d139d900b12e72ec91281c75e11fd0f4711043e4e10f9d9b810c2fac0109b5fc70ff864e10fdde1f60f46490e0d9097ec0d55900b0d1e9e1b0c8796d30c3dfa730bf9595f0b2606030afac1390a1983ba09c3ffdf08ab082c07633f8605c16cfd055a0de80553c884040f35f50353a13102e354b500df2f26007b553d007b4b3c
  | 5, 1 => 0x672f9cd466e221ab6697a280668dc11763ad7214639accc86322c32e5f6d5e525f005ae55e41cc115d703a5a5cb1f9d65c280ef15a87de5359cbd0475958697a591f02015904c056588c5751581bf62957b65b6d5178dd445138e4cd50c9841e4d09e2fd4ba9d3944b7811394b2e40094afef26748aa660f484b140a465682bf45a3d515455e640844e8f338442682bf44203d5b43414496430345694272e62a40fc0b9b3ee0bb243d1c6aee3d044a9d3c89c12a3c36587e3bf2fb083b81812b3ad2cc173a0ccd30395f71133912dc06377d550c37602bf636c46133369ee13535ee49ef35b7f6013568d20132469e65321e5b0831bcc4792e3d8e742e348b78
  | 5, 2 => 0x9b6575c89af483c89ac1077999c9420c99a58be599a4641c9929b0f6982f78af97ea4e3c97710b4e9727c97895fe94f195fdfd1595bf7ddc954c26849410090092e052549247681591f2dbd391dd92f291db0ddc90facad78fd99c498ef611028d7242558d0150558cc45e208c2550a98a72449689ec122c891876d488e933f28862f07a87d617b587347d15870be95084fdcbc1845c6a59843cffa883e0891f83d5bf9c82c04df6814669d2813f5b0180d8dcf47f7356527d91669f7ba0938178871efe76c5c7c37538fc8b749182ff70a7b28d6fa0552f6cb42aa56c6260946b4f04c86b48a2fa6aacc8176a5b70216a5266c669de50d969aa28726939a2de
  | 5, 3 => 0xd2a87c45d2007e2bd1542be3d1421acbd0b7969fd079d437cffa87bdcfc73faecf024d60ce7a50d4cddf4aabcd6594e1cb4d0ee3cb27f30ecafe2513cad8f943c85ae1aac8373744c7c3bb1ac7af4d1ac54f10a6c36c38fac33e0ab7c207544abeafa561bbdbf68cba184285b9d087a7b946d8f3b9088b09b8df9c4fb8a6e9e2b862f820b709011cb6eed59cb5f3f107b49426d8b4761083b4264f4eb2b59b5fb171b910b1357f7db03f0bc3aef8f965adf57aeea9ceb8c1a944e4fea8e39271a7a06cd2a6382d9ba6351360a5c0a34da50cba6ba4ad25baa368fa5ca35cc76ca22682d7a1d4d9c6a1b3eb9aa005c18b9fa5aff79f6d29e19f36a4059dcccfbc
  | 5, 4 => 0xfe601419fc265047fb87c825fb85ee9afaf0dfcefa17d79bf9eb5baaf94f9107f911121ef82eac73f7d4ffe0f68b05a6f6771986f6644bf1f58164d5f559f313f5040932f4b95fe9f4279713f422cbb3f37a298ef123865cee87971aee4b3a68ee3974c7ee187deeed30cfe3ece6c919ecc2746dec255bfae4c449f7e48bb1b4e4529808e379041de282d422e25fab27e23c9204e211071fe1f646dae1de47d9e1656550e134705ae0840833e06d93eae02e2f8dde47ef21ddd1e377dd242d5adcdec514dca0127ddb27634edab44142daa9a1bcda7de461d7fe0c51d7c2080cd741b483d6b4e7fdd5d3299dd5513859d4ee0356
  | 6, 0 => 0x49c3fd9047b47e7047b02f804721a460462e135044781cc0446c22a043b317704208ab2041c76bc041245b30404ce9f03f98bc203c6e6f903a9ed5e036e711c035c734f03580c470339c4f40336944e0311b03c02ed76e002d5613902a306a20282416a0281093e027716780275adce02728fb50256b281024dd8f7022a1de60220f75e021e56b0021284da02113c680210f4fd01c3bc7d01b7e0e001b170490198e5ed01707a38015a6f490150456a01420666011e44e400f8abef00e7778100cf6b8c00ccee9400cc3d2e00bf18a700b0cf8900a7f08500970b640096252800896328006ac78d0068a47a0066fef60050ed180024387b001746c10012918d
  | 6, 1 => 0x9a3d92c0987023c094b076b09458afa0926d25f09213d8509134cc8090c0b1d08e8e6d008e6f60c088b9c3708703363084224d608398e8408181ea20810c4c307fb475307dd432107d0354107ce14c007c7ff2907c45d5007a4ddd307a39d16079a9c53077f82f3076c6b3d07522af6074c94d70728c52107264b270722e32e0718787a07029dbb06fd503e06ef4f1c06d9735906ccbbe406c808f806c3d79406bd92c306ad832f06a78a3d067b3f8d066d3f06064e866b0637d2cf060e5c1806095b1c05eb471905cb592105beae6f0583ed1405708c1c056badd60569e3b50555e39a055323a50534d2ba0506ace104ead0ce04d6122404ca549204a19d21
  | 6, 2 => 0xe90d7320e8e69950e8e16b20e87b56d0e7a45b80e6e88b00e57e07f0e25eb130dff82120dfb619e0dcdcf9e0dc001ce0da501c20d9b63460d8888730d8687440d8463c70d7bf7b10d69ebb40d4c42590d43bba20d08d2f40cdd27b70cc35bac0cc02ae70c5d844e0c5d4d0e0c4d5fd50c3aae990c190d3d0c12ab510c06e40b0c05aa5d0bf3dfff0bf0773e0be457110bb1ea380b9316710b7126830b697d6d0b487f570b3a18e20b10de740ae213d90ac967340abca7d70ab58f150a9124860a85c5fe0a7f7b200a626fe80a5a9dcf0a5a37150a5702b30a247bf20a2300c709fa4f0909ee886109eb0fb809d61b6709c80e5009c79b1009ac330e09a9f761
  | 6, 3 => 0x124229c9123ab53f1238090c12311fa01227f72312230ff01212da8d1169233711600161115c38821146d4a41146bc3c1145a6b511417857111ee2ff111976c610ea986710ea337f10e97a5010e3815e10e2e77b10d9f11710d32c4a10cccd2f10c213da10a61b92108fb9b3107d4db610767a4c106e331a106c985b106c4e0b106b6cb7106aa1d11068aabc1060d467105cafbb1058568a10482973101b84cc100412700fef4d720fb28dd10fb1791d0f8c19600f79bc450f7412130f6391c90f4ac3fc0f497b570f407a3c0f35d0420f29be1b0f0c17350f0723220efe74480ef6dcb60ef560ce0eecbfa80eddf6510edd72e10edafa9f0ed0f34b0ea5ad4b
  | 6, 4 => 0x17791f3b175e167e1750d52317490e84170b83b116f57a7b16d6c022166a756116693480163ee1681631d65b1620b9ea160d76941603466915f28d4115e1894115966e1815934ec9158dc6c7158d38a315731abd1552ae05153d1bc61523e77d151a75bd1516a0291508f45314dc884914c3af7b14bad01614b3ba6d149e7b5a1497411e1490e7b6148b7e5f14887efa147965dc145b541c144ee10e144dd2e7143f27311415241213f7ec7a13da0f8b13d34fad13c2db4113b98fff13ae614713ab783e13a6f17b13a34021139d70f41380f7a7136c3cf913146308130cb00912f8782f12dab0e712d5f09712cfe07112b4ecaf127575271255b865124c5dcd
  | 6, 5 => 0x1d2b956b1cf514841ce64bfe1c9737191c970e8c1c91253d1c89f04f1c6ce8de1c512d171c4eba051c48365c1c4478291c2e15a41c2dd5621c18a8a61bfdf2541bea85751bd0f8731bcce1631bb86d0f1bb455eb1b6b869f1b5f48cb1b464d4a1b177a501ae554351ade961a1ac126f41a8b68771a8a7f4a1a8610df1a6551401a402e661a3e39d31a11b8dd1a0345c519c3a55a19ad922c19a4c687199b9aa8197e5ef61977e6491976869c196ca7cb195f86c5195c3283195b5a391950e27419504bf5192dc7d319151d48190b17ed1909f3b318d93f9918a79c2518949eac188f539d184fc69018064a2617e1e4f517d7dd8917ace86d17a0cd07177c24c6
  | 6, 6 => 0x225405152247f5b321fbdc2d21f40ce021f30a0321d7edd521cb2a0921bf32df21bab34d219657e4217340d92172ee6e21509b0f21438b86213fea01213b642a20ea8b7320e985ca20e568b420bfc37f20add37a2097f38f208e35d5208a4d3e207a598e206e4def202745e3201ec0ea1ff2102c1fde28751fde0f501fd7ea9a1f9759a01f8598d81f2b84ae1f29790b1f1502d11f0c00f81f0661981ef2de151ee6e6eb1edcadc31ed67f231ed347951ec1db811e90bd9f1e879a461e7c231b1e75518f1e6340711e5bde2f1e1139d61e07eb081e06cafd1de8a87b1de427651dbda0291db2d1c51daac0d71d95ada91d7e9edc1d5b79221d5a69331d5098a8
  | 6, 7 => 0x272ee6e7272941d62718c4062712e6bd270e2d9526ef067026ed46ef26e7637c26c5dee726b8bfe526ac27bd267d6063265f62c3264ddd882611ef1a2608ac442603b50e260196c025fe2e6a25f59f9625e485eb25d704b025c116ff25abbe0d25a795df257cc2a72560e4f8251ff28124f7fe9d24e7ba6d24e2c30d24d7a1e724cb68d524c91e2224be3c2124bb557024a77ca424a1a5e22492ff41244f0815244e52f7244b8ccd244833d6242acd002424837a2416786f241394c323ef3fb923d9945d23c6143323c2d76723a8da942373e1a22369c365235fe5c22319248122fe4cef22ea64a722e805ca22ae9575229e4def229b62ef226fa594225d04c2
  | 6, 8 => 0x2d4ce9c52d4540af2d2f14ad2d114f4e2d036d3d2ce91d332ce7a99e2cd2b7a12cae2f452c8f1a172c85a2af2c856e9b2c84f2ec2c71c5d72c6e01d62c2e51942c225dae2c12862f2bf9652b2ba9181b2b8cf9102b657a7b2b3a4c4e2b0a374a2affed782afb42b92ad4a7602abddd612a8d3c732a69c8122a4c7b362a2e53372a2958892a27352e2a00acc229f3938229bfaf70299b2d262981bbfd294c50622934269c2930661b2908507228d82d2228d42aad28b6813f28b12f7c28a4832f289f9ad62896304b288d2e87288899a12881f984287b697b286afa73283930ec282aca7728294a9d28087c642801900927ded55727a16a16274b517f272f7c36
  | 6, 9 => 0x32882cea32871fad3284005e32523d8e324cccef32485b9d323419cc322f094f321224be31fe05c631f9a5e831f52a0931e2354031dfd5b231c3dea931bb9a5a31b9ac7931b86d8331aec366319e4bcd319bf51e319bbac53187f2b3317f201c31649dc5313a01e4312efdb7312a932030cfab2830ceb54e30b9362330aed60a30a7b3af3081708d30733a2030624aea304644a5301fbc44300a5fac3007407c3005149d2ffc53772ff797da2fee626a2fb57acb2faebb4a2fad418e2fa86bcf2f5223272f470c162f28a87a2f24b72b2ee7338b2ead626b2e8e9e7d2e3e0f752e1671db2df61c272dea79f82d834eb32d82e4a22d6588672d5ebaec2d573d1b
  | 6, 10 => 0x372d15453703b4ad36ed518f36d33ebf36c4337636be49ba36ba470a36b456ef36ae1f0636ac6e8f368c12f3367f0fb33676f266363816573632fbe63605cedd35ebfe2135e3426635dd867f35c90e8835bf1563359553413582b4bd357e859a35793436356e84973546300835268d8235241af3351c808c34fe1ea634bd92e334b1b3d934a551ac349c2a9d34870f5a34702ab8342c4bb23428210f340e56e6340a24f033e00d3a33d8a31133d88edc33d5e7fc33c771b733a40985339792c83389f92c337033e0335c5519334a2e3c3343633e333fb641333c7658330caea132efd40b32c7e93732c5f6c132b396be32ad2da332a8cdcf32a284ca328dc6bf
  | 6, 11 => 0x3c69fbb43c5995c43c46a0fb3c41f9c93c4114823c186ddc3c1244713c0f41db3bfdc2fd3bed7c1f3bebfb3f3bd98a393bcc4b8e3bc1b2863bb02c833b8f80613b6a04093b5f2eb93b2f1bec3b27e3043af479123aefc9ab3aef136b3ad3aaa03aa3835a3a89a1533a8997413a835f673a7af62a3a6349363a0bb4653a09c60039fb7f1539cae7463981d6d2397c904939789dd0395f94e1395b99ff39586dc13936b2b93932cf6b392302ae38f8589938e746f338d9e54038d4e1af38d297543896e282388cacc03885f0ea387a07e03836e3ad38362554382bf0e7381aa4aa37ff70b737ce5083379a7acf3795ded73787a4aa3776c274374e3a6e374018ab
  | 6, 12 => 0x41890bd04182607841765e7a4162e501414f3085414c16ec413fb9aa410747f040ec895640dccd9540d9706440c1841f40b5804c407b6ddc407523514074df884064933740452be74038d5dc4027ee413fea2dc83f9a3f523f99636b3f7e6b503f6b30cf3f6057293f373c643f30b5763f1eecef3f11b3133f11611b3f0f01ae3eeda2f53eece9ed3ecaf7b83eb2f06b3eb1d62d3e8c2e743e6dce163e5774bb3e4d25a23e42cf9f3e22d1063e13ff0e3de9382b3dcea8cb3dcc21b53dbaf4073da2639c3d9d81a73d9200893d6089e83d4749e13d317f4e3cff53bc3cf74d003cf58d303cf33d923cd551283cc117773cb8f8293cb1bcf83c9449643c880b35
  | 6, 13 => 0x4647d09f4624d831460cd73045fba29845ef580545c4616d45b4ec0f45a84262459f26044592b9f5459208cc4579f94f4572ab194566aab0455fbafb455706f545328eae45235c1645232a8f45166e0d44e9f5b344c6f80a44be5af244ac34cf44a9aedd448a599544727d78445aac6c444d540a4444e7f444262f59441ceac043cfd02243c99bfc43c22f1743bb345043bb1fb443b3b11743aebfc64396c3e04388708343880c434379895843776804435559a6434144964339ce2443348b3c42c7b64542c3380842be1dbe42835d0c427c2a334256b7444253c623424b275e424b10224243105b422517e74203092541f1f92941c535e141b4ed4441a1972f
  | 6, 14 => 0x4a6731314a611d394a59e61a4a5305234a4f6c814a4343e74a41375d4a352d3c4a22f7524a14f42e4a099c5f49e86ade49e161e449dd534b499b62104995ab174995804f4992be484971ec70496e0a7749688d79493fb5a7492b8322492aaec448fbf5d548facd0148e58c7a48deb89248cd9fea48b031104899c9b04898e8704896514048948327487daaa5486b1d524865e3f54864a2d64863109d483ef6a448234ad94802432547eeba0147edb25c47dcf64447c2b8a647c0492d47952f3c4787814f473ca83a46f6bd9d46e3b40b46da9e9246ca3d1146bd5f23468d23fb46870bba467fd565467a6960466769b346587cb9465682bf4651d54c4647dc51
  | 6, 15 => 0x4ea7c3b64ea3e7e74ea2d9684ea122424ea0fdc24e9613254e8ca6b34e89c66b4e450f764e42782b4e1bbde94e0a19564dc98a5c4db9c2c54d9f879f4d79efbf4d77ab074d76225e4d62eb2a4d578b594d52f8644d5021064d4a9e7f4d35b9f34d3224c34d226cea4d205d054d19127c4cfccec74cef0d564ce877bf4cb9add84cacb7c74c961e344c93907f4c8c98c74c856c514c6a8a524c5f5e5b4c58a61e4c42d4bc4c29b3ed4c26e7084c2526b84c1e19f24bd7e5204bd0eb074bcf77c24bb1eb4c4bb17a774b90836b4b7caab04b7732394b5d7f3f4b4d31944b3cdc734b2fe0db4b2690a84b1441af4b0b17e04ac4f9c54aad44624a86009a4a6d7b30
  | 6, 16 => 0x52c0332252bd6d9652bb8ed952a4570f52719d31525438ed5214cc8851f0a8db51d9243351bee76f51adf39451985e7e51813f54515f18c3514f223c51375ad45134b181513219a15131e85b5128fd8551278ed851112d5b51056b6550eb311950e54cad50d2efdc50c081b750bbcec350a6445d50a1d65050a1877b5098a31b50974e525069a1c7506210e750581fa9503e8e90503c354e503ad67d502a04c7501b79915019d2b7501490da4fde0d8b4fcc0b1b4fb41f8c4fad01ee4fa935334fa22fdc4f99513d4f87ca304f7549bc4f3c12f64f018ba84ef50f4d4eec71084ee83b0d4ee7389f4ee3a99f4edb2cf44ed39f194ebf839c4eaa5e0e4ea8f360
  | 6, 17 => 0x575c357c5738c8965733eccb57333aac5709a0ce57048dac56fb12e256e6348056de7b7a56a809e8568998fb568834af5667c082566049e3564852af5643d2745621bb68560b932555eefce655ddf31455b7ac0b55ae2da655a334f9558acbc4558763e8557e24d655747fe0556eacb955336d235525f17e54e74daf54aaacd354993738549733635462e2ef545fc3a0545ba0d7543154da541d84ba541aaa685406bbde53f7bced53f5e40b53f27f8453ddb75953d5692a53c7623e53c0d87f53baaf1453b08bf953acfdc3539d9afe539d20245370ef0f536d6fd35363b5f5535b09f353406107533535615333b2bb532a125d531322715302a98252de306d
  | 6, 18 => 0x5c3ecf5d5c2e49325c071e525be8e2c45be7bc2f5b9f76cb5b5d9a145b4a368a5b3dd7375b3afae95b2a0c305b18a40e5b0e92ad5b0dd52e5b0addca5afd41e35ae5c1e25ae1a9185acbd4835a98655a5a8a50e75a7232805a6db1f15a5ca0695a4057de5a2cc3f45a28ece65a28d6055a1cb9885a1567d95a12d7a25a11148a5a0b86a05a05be9259d9829b59d35ed659b337d759b2276759a9fd7f5995303f596d1b565957ac9f595285b6593895d7592b136c59091f7158fb595c58fb284358dcacd458c393c658bcfd23589b9a1a589ad2b158901a3158567be2585146305826d37c581b93d05819cd7d57e1921f57c40f8457c0196657a75bc65788b3c2
  | 6, 19 => 0x611822f360fbb54460d957bc60c207ab60c081b760b624986082923360641d69604ca45f603c5c3e603bc57c6038df06601add4360180b65601073bc6004e5135fa26abf5f925c3b5f90901e5f8c38565f64c27e5f4e8c935f4ae9c75f3c4d2a5f16df6a5f050ae35f04d86a5efafe985efac05f5eced2115ec927305ec234615eab866d5ea41ea85e8eafc15e86c5d05e63ce775e5908365e28902c5e2885a05e17071b5e09cb8d5e04f39f5dfe1ab55df0f0025dd0206d5da858db5da631e15d8726315d7bba265d6f028e5d64104a5d4da9fa5d46aa885d2c991f5d2225365cea777a5cbe8fd95cb8442a5cb1f9d65c8d9e865c8af0e75c7f469c5c4e2039
  | 6, 20 => 0x65c1df4965abd2d665728722654b7259653d59ad6528c75165212ab165108a7e64e3efee64dce18b64d11d4964ce0b9764bf0c6a64b3cf0f64a3798764939ac3647c9a8f6472c8f5646fa0cb64648ed9643b51ca6415442a640d757a6404bab363ec675863e4ecad63e1411163d624c263c6fcd563c0451663bea6166377e4b76368d1ad635e23ba63492e4e63478f7763474d086341b5bf63388de66323347a631b7cec62f3e2cb62d8cb5d62c582a062c3f42d62bcac5262a0c7106298f3f7628b06826258019b62432c2162405679623b5cd46226d8876214991e6204959761ceaa5361beb3826195867b61885941617ae58d614585ed613c1a6b61347f8c
  | 6, 21 => 0x6a53a82a6a452c5e6a2be5f16a10d7266a0d66c86a081d126a0454a469f79ff269de50d969cb56ed69ba67b469aa5f6d699c1eab699740ef69904ec969742fbe6962722869579080695766c86954badd69491b85693630916905ae3968db5e1668b9e66b68aec545689a2b3d6882bb6b686528506864e5616844058b6842c5d96823be4d68155dca6801134568009b7367e4be7e67baea2f67846c9f6747166e6737cd5167377d8e67351ad467190d06670d2edb66d2137966c7c69766c44e6566bef4fb66b30a5e669d85b66698910a668ba78b6664d7756654f7c66644e847663f35d366366fae662d6245661fdb6b661d08486601a60a65ce607665c7f1e1
  | 6, 22 => 0x6f9b87976f866c546f7b4ae16f55b3016f530d7e6f2c17a16f05619d6ef970426ed9c95b6ed892096ecb25806eb0d6ec6e92c66f6e685c096e43d37f6e2dbd7f6e1e97fe6de0cc246dd8071d6db3a8626da79d046d9722a26d8d23b96d80c7d46d601cda6d3c1af06d36bf876d2ca9456d2bf41e6d142aac6d0cc8936cf91c626cebafd46ceba5346cd097f46c78282b6c5a2b046c42f4736c377ffc6c35a95c6c2b2fc36c2167796bca71ef6bb0d2d46b901f0f6b8facf16b86c4ba6b7ef5b76b79a3626b5b075f6b4f04c86b1566386b01f39e6acf51106ac464d66aba7bd46aa9632c6aa44ba46a91eb166a758cf26a6b6d266a66d3f36a596de76a564822
  | 6, 23 => 0x75d7f1f175c8eca175be51af7580e4917578e3667578bad17573865d7549c0a3752968ce74ca4a5274bcc57874b5d80d74b2286e747a157374724626746a05ee743ebc9b743a40bd74391d8f7429f3ee74297a2b74249e60741cfe84740bdf8c740a424e73f08fca73e5da6673cb755b739fa278738ab1167383c64c7376ad0c73706ce4735f2646735957627335d40d72ef88e372bb7fb8726e0668725cfb4071d0c3e971bfd8f371b8b9ee719c9ae37171ba32716670a77158308a714c526c70e86e8270e70f4f70d935b470a60fa6709e611870862150708108ee707ffe3f706869f57057d4307048f8717047966e7020915d701f5dbd6ff14a9a6fe98c42
  | 6, 24 => 0x7b4b54ee7b38b66a7b3832d67b2e13387b0fd2567b0acb617ae169ca7ae0711a7a98c0657a927d627a840ff77a5fb4237a4ae74b7a47de6f7a1e49e97a149aec79fd338479e743ee79d35dd979ce9cdf79cb24e3798bc690796740f97962f6f2794b06347938b357792ace8779200ff078eb4ea278d37a0378cc2df578b4badc78a8d35c78a3aa1d785b0b17784383c478338b1a78310b0f782415f1782071d377f3f8be77d6596377c8fa8d77beac4177ad19c37789f0e877893add773c4ef8770e4b187701c61f76eed6be76c4582a76a475a7769efbad769ac6a3769aaf1476937e29764fb68c7643e3af763905d97637723a76065f1a75e2610f75daa356
  | 6, 25 => 0x80ebe79580dc303580d9dd8e80d23d6a80ced64880b07e8d809b93758070ba338044017e80358ea8800ad70f7ffabbf97fe1804f7fd9ddf77fc4ad937f8df8f67f81f5237f6de4e77f58b10f7f52a0777f4156ea7f3fd38c7f32b6d07f2cdbe07f29359c7f054ab37ef826717eec3b1c7ebf5be87e75e8837e66b4297dceb9d57dacb55f7d9e80da7d9388a27d5d42b47d269f027d199a797d067a657cec619f7ce152ef7cd22ef97cc492db7cbf8fe27cb5ad027cad88657ca506287ca370d77c2cfebf7c24c9a77c139b827bf653c87be851097bb0cfcd7ba5d92e7b93b5de7b901b097b8d2a897b863dbf7b84426a7b8284407b811f507b6b98707b521bdc
  | 6, 26 => 0x856cd82a8551fa268549db788533460d852ca7858524f1908514512884e4ae2c84b3f0f384acbde384991c07847d16f28474b7398472e3358467706f843cffa884293079841f9df68409be9b84075be3840747ac83fb1a4a83e1bb6483db047683c3ad1c839fbd4d839977e98388948a838294c98378d0cf8373aa1f833e539e833bb76a830bdb16830677ff82ee16fb82e9d90c82ddbc4b82c04df682b9cc438288e29682861c1d828038a78272df24826bcef78268dd07825afa19825aade8823987f882181f808213353a81e5d1f381d9eca181c3ab3181b4b7bb819a9741818f6e3d81897e1b81513246812efbb88115682e810c342a810749d280f5fc99
  | 6, 27 => 0x8c78e2518c7013e08c43bf138c4297358becd1dc8bea21d78b9444f58b8622af8b7e7e938b5707e88b5702658b531af58b5315968b3305c98b31450b8b22dfa68b09a2dc8afb72418af19b8f8acfac218aaa92248aa6680e8a959ceb8a5e7ead8a5bf1058a2381f589e9d6fb89abdb4389a720b08989236589882e428980b6f98953a5b989521f4588fdbe6b88e557b988e3ff4e88add6bb88947aa58890a511886637e088356edb881102e787d5446287cae95187b92c198790e99187347d1587191cef86f5063986c17ebc86b8fca086a5c504868e67f086867547865b0469864e8c378609405d85fe4e5185cfbd4d85bdff9085bc2eb185a0bb688582fe3b
  | 6, 28 => 0x90613da6904fd7db9042beac903ce34d902d5b0c90209ce28fe5b8198fd8dc358fc335a98fc23b448fbe36538fbc8f668fb3ca5f8fa533778f9e4d1a8f9d98a18f9091948f6e4b278f5956228f53be6a8f4bf5718f1f6c258ef856458ee68c3c8ed8b1b68e953daa8e8d1df08e8cffc78e704c098e3d75c28e2f4e598e17de078e127f6b8e0990ff8dfcdf188df726098df227af8dc9e7498dbe76148db8b4968da76bbd8da3b4098d70fa2b8d62e99a8d6287fc8d5541328d4885c58d36caa18d3639c88d2a1b628d24b7108d0e12bb8d0d6eb98d04f36a8ccbfc1e8ccae75c8cc7c7918cc45e208cb8c27c8ca614038c95ff338c83f89b8c810a2e8c809c4e
  | 6, 29 => 0x94d2bbd094cb4c2594c70af894b5691294b37a44949f148294908d08947d8f9f947b8c7a9469de269457c7799425641a941e3ad293fd8f9993ee1e1493e6084d93a638ea93a511b193a4b7de9397922693968a269391693f936d6a47932823cf932815ae9315346e9300cc3892eb866592d330b592c431c49296697f926a337492638cec923ffdb6923349c59214f6929208fdc891facad591f6280391ecdcd791db2e5091b0fdaa91aa5a5191a689a2919e0efb918ca7f9917f7b8591774a66915efa7b913d95679110356e9109482190facad790f8155e90ca7edc90a6e8c290a68713909840cb9091224d9090639e908e68e09089e26c9077087190738bc2
  | 6, 30 => 0x99219ac7990cccb5990af57e99044d1798f04cfc98dd896198d9029e98d52a3298c8448998c0a9b1988e3430987672569850f42b984dfe6b983c068398354bba982967ff982794e5980eaeb998036e2b9801f19497c591b59784b6a59761505b972fa6719719904f970da90a9700808e96fc981196e95c2696e2e06396e098e796c8a1c496c64cfa96b39624969347ee9687772196865bec9669b5339669206d965eed22965b1f3e964e0968961603ff96053d6d960061a295fe324095f424fd95e76a6195d07dc695c2e81695bf7ddc95bdb7e295b7230595a7389d9597c254955cffc6955575c59553ffbc95243caf950877fe9507a68794ee303f94ed45c1
  | 6, 31 => 0x9ecad1af9eadf23b9ea897bf9e7f541f9e41d07f9e41297f9e3b5e109e2dc65d9e2abf479e1c21819e0b50bc9df814d19df45cbe9dce171b9dbb069f9da20e559d721bf39d61814d9d2635819d13f6189cf167cf9c7227e79c6fbe119c6e167f9c3b77659c1d8d759c18e74f9bfbfe6c9bcc27ed9bc66b619b9b45a39b862b869b557a699b3bb9389b27dcd09b0bbdc59b04420d9affe0d99af59aba9abfff099aabf5ff9aa9a1fc9aa68b4d9a8fed189a8935599a815cb69a78114a9a75c6029a394e179a36ce599a2c5dc49a201cbc9a1ea7ab99f7654b99f67fb699d8a21899d4e40599d2048499c7e27099c1a81a99799822995ca03c993739169931d3d5
  | 6, 32 => 0xa50b0a01a4e5dea2a4d12417a4852875a43b8d1da4232e6aa409ce84a3fb7575a3ef2ec3a3e0ea8fa3ce9e92a39ddb3ba3998837a37ccf2aa3495858a3466feca32705eca3231b47a31907bda3162a41a300703fa2fe209da2f65150a2964d82a29371aca2767faca24a70ffa224ac01a223f7a2a21eb3a4a2185d21a2110841a1d2e441a197ee04a1975ef1a19076c3a1734893a1554f4fa1232981a11f3865a1104f8ba0f46d75a0e8de9ba0cca8b2a09d41c4a09b1f2aa023f7f29fdc3e859fdabd0c9fc290d29fbd1c339fa8567c9f8c37719f6524ca9f64b6dd9f55f36b9f4babae9f4667b09f4662739f42fae99f364d909f3345e19f189f049f03e6cf
  | 6, 33 => 0xaa4d43a7aa2aebe7aa277c36aa1769a9aa14d430aa09b30aa9fe204ea9d262f3a9bde044a9bcdfb1a9bb98f1a98398f3a97e30e6a955eb3da929f328a91fb509a91d09a4a90f5829a902cf31a8d7cb66a8d7282fa8d0c97ba8a9d57da8a6f9fea87e1822a85f09faa85d3337a852f58da831e22ca82b5118a7fd038aa7eb8b52a7e64a35a7dfc319a7c82357a7ad8c25a7a06cd2a79bb969a797ec63a7858533a74f3042a7463ba7a726a197a720c473a70ee058a70a828ca7076b63a6fa16ffa6eb4923a6dc7f07a6a8d762a69872bda65a6459a61ebbe0a5e581dda5ca04b2a5c0a34da5a6417aa5a5cc2ea5527708a5420d8ba53f7bdea52e65f8a51a6a13
  | 6, 34 => 0xafd73875afc0a5e3afa5aa8baf8cadceaf7fe476af4b61fcaf4b0b6baf3e1995af23fb5aaeeaa1d9aee0b6acaedc9593aecbdfe5aebc97b5ae9485beae81d745ae67fbfbae5ee0cdae5de8edae4fac10ae23021cae102aa8ae0e0b74adc5e519adb915e7adac92cbad9cc5a2ad9888faad8e966cad72942dad54accbad2d94e2ad104856ad0e381dacf69531acf597a2acbdf427acb5c491acad40fbaca8b80fac833dd9ac7db598ac7c70d5ac72bf77ac5be4e7ac420587ac31d569ac2d6533ac22b03eac0f0adeac06d880abdb1b25abaf7423ab8e8880ab8bfbb6ab8b8640ab83a67aab3b3669ab357f2bab2de287ab174e44aaa3fdbbaa7097a8aa552897
  | 6, 35 => 0xb3b46d29b3915b52b38b369cb3824ce4b38117f4b37d4331b340c5fbb322f5c1b3136853b3096afcb2f74948b2cdc14fb2ca10bfb2a273b8b29c8d1db298f1d7b2945a18b28ea75cb26a8af9b26869acb24db15bb233544cb22b9b1db21eb77db21a82adb219bac1b20402ebb1d1a38ab1d0120cb1bc9d93b1bbb0f7b1a42bd9b19cd5eeb19518b0b194e3a9b1945bddb182b1eeb174d2fab174cdacb1722340b13c9edfb130bfeeb1207fd4b0f9c0f8b0cf7937b0b90f5eb0b62913b0b2eaa8b0af902bb0aa7e92b0a8cc00b0a52fbeb0766890b05e1bdcb04da934b04ae021b03ee8f2b02e06efb01efd54b01bdc41b013f677b00c1c23afe5e0daafd81150
  | 6, 36 => 0xb8838ba5b87316acb863c8fab8638784b8428077b83f1eafb82e78c5b80b0f2ab8087ef1b80879a3b7e2414eb7de9c8db7beecdcb7a2cdd1b7a087a7b79a4243b763e704b72db5ffb7144663b71116c1b6fffff1b6cf5e8eb6b36341b6a2ce3ab6905d16b6807c4ab6798e9ab639d54db5fb41b5b5e267ddb5e1b6f0b5e1a8aeb5da9890b5b75727b58c69a5b57273e1b55ace8db5543912b546ff4db5406b4ab525fd4fb503e711b4ff604eb4e4909ab4dcfa8fb4c5456db4a6abaeb494cdd3b4906b40b484ba6eb4814cd8b47097a5b46da288b44d1eeeb4458a1bb43ebac8b4284f44b4196db6b41944aeb3f09e54b3e83cd1b3db174db3d20cecb3b54960
  | 6, 37 => 0xbe42ed08be3ebad1be2e3c0dbe0ed71ebdfdf51cbdbc3719bdb9293dbd8d2576bd1bd507bd177c7abcce8ffebcce6738bcc3506bbcbfe806bc9b692fbc934f9cbc8e4fb8bc865658bc8246a9bc7ad650bc4fe7f5bc3bf4f2bc3b75e3bc371945bc1d0325bc0e880fbbf07120bbd76afdbbd642c7bb9ecc05bb67b744bb34eba2bb328214bb1acc6bbb0f2469bb0c8840bb06c4b9bae9cff8bae8c666bae5bae1bae5672cbae3eb25bae0cae5bad67a69bac40a8dbab4c5e0baac6a97ba5ed2a3ba438913ba17c9c5ba052b41ba04a7adb9fb9dfeb9d2e626b9d087a7b9b88f02b9ac0cbdb9695cedb9653685b9643953b93fc994b91fed18b8eb02efb8e1edeb
  | 6, 38 => 0xc3179d11c2ec12cdc2e4fb72c2d10b52c2a4e2fdc296b523c2764bb9c262b3bac2613d87c25f196dc24b2f0bc23f9dd3c23ae89fc2289c0ac21ec994c21b8bc1c1f3c6fec1f06262c1bc438fc1b702bbc1913dbbc174145cc15241bec13d4af8c1329cbdc132758bc1276ef0c1194d70c1165680c0dfaa11c0d255adc0d0d8bdc0c020cbc0b8958fc0b5521bc060a091c01d00d3c013a58bc00ce055c0081c09bff93f9fbff74d00bfacef91bf9dbdfdbf8eb4d8bf82845dbf513922bf3991d6bf38bdccbf27ec29bf150a90bf13c1d7bf0f6539bf06a4a6beff635cbed78427bec69231bebe0ec0beb788f6beae8ebbbea09590be89a0e1be890e91be631743
  | 6, 39 => 0xc87b1ebfc84c03a3c8451384c836279bc827eabec802f5cdc7dce7d7c7bb4417c7b38c8ec794af50c782e470c77cda4dc775c4c3c7636435c7575587c7219a64c71a69c5c70a293ac6f01574c6d99631c6bd7726c6a33805c68c931bc643629dc63010bac60edeb8c5c11948c5ae57b1c5ad7effc5a4d316c5783282c55415dbc53176f2c52d0181c5237affc52293c1c517e9c7c51511ebc5133493c50ccf34c4f71588c4f23cc7c4d21492c4aa987cc47f0993c47464bec46989afc45d30d8c4494e70c4438906c417532cc41596ecc3ffbae4c3fb3421c3aaa1a1c393d79fc37652fec369c7e8c35687e6c34a2e8ec345d1f0c3404222c32e50d2c3242317
  | 6, 40 => 0xcd56adafcd3a8ea4cd393586cd35f8c6cd2f9a87cd2b085ccd1e7d1ecd187533cd16f9abcd16f153cce4fee9ccc9b407ccc90ee3ccb05aa4cca1ea76cc89103ccc5411dbcc488516cc22a61bcbe21467cbdd441ccbdadb09cbd9e390cbae2635cba907cdcb9e4936cb8a8ddccb58071bcb3e4944cb2fffc4cafebd09cae9f2bbcadc3154cadb186bcab3db5ecab20f29caa4d37eca70af8bca58b31cca55e518ca46d7f1ca220858ca1c25c8c9f87880c9f06c15c9e6e84dc9c877b0c99101b8c96d19adc959e7b6c94e567ec94d3c1fc949a14ac92eab53c92d823fc9242677c8f91e14c8d5da41c8d081e0c8bf1daec8ac06a0c89a339fc885b61fc87cad4b
  | 6, 41 => 0xd239df1ed237c3c6d22b0b99d206b773d1c5a1a2d1c0cdedd1bc92d8d1bbd0f9d1b47072d19c6925d1910c03d179ef75d171fe6dd169122dd15f917bd15f85c5d138853bd129373cd109f643d1085540d1078711d0ffbe9cd0ec3635d071c989d061f1fed04e4225d0470ebed04268d7d03fa25ed02b6f52d011817acfebb569cfea5e3bcfe4965ccfe031d7cfbd4addcf994254cf8b4cdecf735fdccf72fbeacf572473cf330d3bcf2db27dcf2569d9cf15236dcefaf20fcee881f9ce850d72ce738c85ce45d96bce3ae85cce2f3b1dce1dc8c9ce16d0b0ce169538ce0e544fcdd4b2a2cdd1c269cdbbce3fcd997d95cd8bed7ecd830333cd736896cd6fb1d9
  | 6, 42 => 0xd6db2390d6cc26a4d6b651fbd6a6a5e6d6a1b362d685b9b2d681ac98d66d08dad661a58ed65d37bbd65a1ac6d61bcba6d60f57f3d6071225d5ff3dd3d5e3f4edd5e25cf3d5d24c56d5910ca2d583480ed55324bed5499f35d53705b3d52be48dd5128184d4f50f34d4e6df3bd4df0367d4d440ffd4c10514d4bf194ad4b5b823d4a83640d48cbc66d486bf24d474b519d470724bd46ed2a2d4630c51d4369610d429749dd4207493d41e6794d41ccb10d3ff2867d3fc8772d3a7741bd373f780d3658090d332de8cd3315ec6d32ec631d3268e19d3094b08d2dec766d2c4eeafd2be11f9d2ac1721d288d0d3d274eb2dd26435e6d2526e28d24d01efd23c07a8
  | 6, 43 => 0xdbe06c38dbcd1d99dbcc05acdba086a8db76dfdadb2c04c2db0dd160daeb582edae0816fdad5bad8dacbd35fdab17432daa9a1bcdaa3504fda9c8d46da96bff6da814efcda708422da6dbe56da45bf6dda3f8c3cda3ea316da3d7edcda0a3c07da02c20dd9f562b1d9f45102d9bf4193d9ab7765d9a47bd8d9a3a818d99f30b5d9840131d9831959d981d508d979754ad94f3a52d94554ced9398f66d92490a7d8f2a17cd8ec8c0ad8e7a3e7d8e29d1cd8dc65e7d8c3291dd8ab21d0d86e1b77d83dfa3ad83c38d6d83c1955d7ef7eb9d7bf8d9ad78ef03cd76f4a5fd7666c40d75cfad0d75aa907d7561379d73b5845d73691cfd727d046d701c091d6e4f247
  | 6, 44 => 0xe0472129e042936ee02e2f8ddff51ae1dfd5ad07dfcbbf74dfc3610adfafae44dfa534abdf470865df40d16cdf3a5626df37acb4defad26fdef02875decc56dedec4d684deaa2a7adea5698ddea4139fde89bdc2de76a3f3de5af73ade4aa88ede3480bcde236814de1e508cde1dea4bde12dc87de039305de038f38ddef91daddc30742ddb3061add8e95e3dd744ce2dd71a4dadd580b4fdd5585cfdd460a4add3bec44dd277413dd1e109edd1982b9dd0e4556dd0010dfdce287fbdcdda92edcc489a8dca3fe90dc95ac6fdc8627fbdc7cc7ccdc6ebc71dc688578dc5f6923dc3a1aa4dc17dc81dc120c03dc1127dedc04a18edbf3ca6fdbef04d1dbe1a6e5
  | 6, 45 => 0xe4c155f0e4b865dfe4aaf65ae4863bdee4743979e41d9d0ee41b6115e419d618e3fb0dd6e3fa79d4e3f74f03e3e26edde3dd50c9e3d72860e3cf8a40e3c87741e3a94cf3e387903ee37d751ce3773e23e3757776e3753b27e35c8135e3253936e316f69de30dd6aee2fc8409e2ab9452e2a40b68e2842638e26c9cdae25fab27e2494401e244c770e24039f4e23677e6e2353c68e229bd73e218f3dde20c44cfe204c387e1d2aa66e1c2c627e1adefeae1a9fec4e1989ce6e18d85d5e18d0093e165b7dfe11e18dae10504d5e103af6be0f91e38e0eb287be0db269ee0d62946e0ba5279e0b33483e09b5336e08863d5e0843541e0840833e066e1d7e0570125
  | 6, 46 => 0xe8bca895e8aa32c1e8aa02bce8954e14e87e9016e87b3f71e8793220e86e60c3e848b8b0e813bd80e803160be7fa5b3be7cdd34ee7c96f32e7b0eb8ce7b005f7e78168b1e767a430e7649909e75e9919e7428c69e7378986e7319f12e70d238ee707d935e6fe5703e6f3ad09e6ecf779e6e69333e6da781fe6cff7b5e6c9fcf4e6c47bbfe6aed11de666190ae6614eeae65dcb42e6532412e634dc25e632183de62b5752e6163fdce5f3166ee5f16b88e5ee6b45e5d6f763e5bd2872e5b4e768e5a79585e590a7fbe581de20e57667b4e54a1c88e529a6e2e526d930e5219532e50508b7e4fe1f5ae4f36053e4ef478ee4e12dc2e4d1bfede4cf1ae3e4c2c515
  | 6, 47 => 0xee2cd747ee247d95ee23d08bedfed10aedf6a642edf54bdeedebff52ede70a39edd9dd4cedc90df9edc2bd90ed984ed1ed7f5301ed36436aed3053f3ed2bd102ed292047ed0ac5f0ed04e5beed02330fecfd23f0ecf40587ecbe123bec9440a3ec884faeec877b27ec8242a6ec7e4d77ec565ad2ec558a43ec3e63dbec23bed0ebf7e90aebdaacf4ebbfa004ebb040d6eb9e1ad9eb9cda82eb8e143eeb2a19c0eb191113eabbc5e9eab77b1fea80acdbea6d979bea58708dea484c04ea3ce4fdea29e71bea02e8e5e9d325ffe9bedf27e9bc24cae9a248e8e9738f04e9707292e95e55a0e945c1bce92b7006e91d077fe9153832e8e55af4e8d7f4e2e8c6b739
  | 6, 48 => 0xf2c1e79bf28d05daf25e7aa3f24decf9f24d8ccbf2238235f1f32301f1ecc14cf1e0b911f1cfb4fcf1cd4008f1bfa95ef1bcc59bf1b4fbb6f1aed24bf1a9bb28f1750596f16ea4dcf1389fc6f131103bf121c073f108d86cf0fa9eaff0ebcf8df0e113eaf0939f61f0847ce7f0673c29f0666687f060d0b4f0344cfcf02fb1eaf002829df002435df0016c3beff58dc4efef5e1aefcbce00efafad8bef97db68ef7540d7ef4c7be8ef49fd04ef431fbdef3f4e1aef3e15c7ef3db384ef1c8b52ef116b50ef068041eef76908eed68657eed16f34eed169e6eeace534eea00210ee9658e8ee90b84cee8a9396ee8074eeee78cbd8ee7351b4ee64d37eee5ee79b
  | 6, 49 => 0xf7751f32f7702446f769b171f744d79ef72f54abf72e3071f71f5682f71792d3f6d2089ef6c8de6af6b63fe6f6acbf5ff6a1b8f4f69881caf68e182af683f982f65dfa96f61a2965f60621b3f5fa8e5ff5fa2ad6f5f8fd82f5ece40cf5e23b1df5e027dff5d84ab4f5a51193f5922468f55bac38f55b1ea6f551fed4f55172a4f54aee57f52a2bfaf51a86faf5129d98f509b1c7f4cf8429f4cb6ef5f4c47380f4b95fe9f49b58e2f4940ed1f4898a1af47990ccf4637f0ef454f520f430e5cff4274364f3ff75e0f3f981eaf3986926f397577bf395aa44f385c8b7f367a4f5f35ab0a5f34dc1aff33eb27bf3181916f31360dbf30c7d3bf2e7ec39f2e5b985
  | 6, 50 => 0xfc961bd4fc925f79fc7745b2fc7582d5fc2c27c6fc031d9afbe3f29afbcd83a0fbaf0738fb9b04d5fb9adc0ffb89af5dfb7f6b5afb66190cfb650da4fb5fc473fb4d49d3fb4ba975fb4ba8cffb42aaf1fb2ddc00faf2b48efaf0dfcefae71b23fadccafffabee066fabb73d7fab503d2fa7c0257fa6c731afa511fe8fa3ce564fa1d2392fa1c3375fa1ad21cfa131ed1fa11c818fa0ec233fa0d025bf9f74115f9c8911ff973a959f970cdbef96a8a08f95cc2c0f95c2f28f93e5039f92d5e2ff91f3118f901dbacf8fe2343f8d3f43df888ce2bf88403e1f8643206f81b3201f80adb2cf806c9e8f8020babf7be2035f7b50185f79d8584f79af572f790e489
  | 6, 51 => 0xffffad9bfff67282ffcabaaeff9eca84ff941342ff9248daff8db214ff74d7cdff73d0e8ff68e6a9ff59880dff579ee7ff1f224aff09a572ff04a0f8fefac24ffef71f56feb39170feb10411fe8d4424fe6e9466fe6ba077fe69ba72fe539049fe486f2afe4198fcfe3eb506fe2c5478fe26c8bbfe151991fe05d688fdfdb1a8fdf4a2a0fde93dc1fdd88395fdd56282fdcb0fb4fdc41426fdc0e7dcfdae2d85fda28674fd8d4fc6fd866769fd76da79fd749fabfd6d0a67fd59a490fd40a155fd3d02e4fd09ecb8fd03f230fcf71076fce7d325fce5cc76fcdb54f4fccdb276fca2e857fca05fd9fc9a8717
  | 7, 0 => 0x336944e0331cac60327fd870313d5cb0311c44902e8500f02c85ac302a72df302975820026c3380025e557e02463e47023c57310229321f022445db021dfac802137a50020a34950205603501f45df301dfe0b301d07c3d01be086c01bda42401a4b024019f51af019520ef018e690b018c5de90188bf72017c7e0e01766d810174cbc40173fc5201722c80016d7b82015f4010015da23b013b890c012d94cb0129179e01271ba70122554d01189fc60118105d01132d9600fb7f9100f0916600ed33c200ea61a600e24e8900dc8ce400d48b9a00bf0b8000b0cf890063460a006237a80053bc06002f48270025265100242408001c45a1001611440010041b
  | 7, 1 => 0x6487f4b063e36ac0626d8910620bd3c060ab9860606f3b005ee8e6e05e09f5605d2cb9505b8ad5a05ab6a7705aa94bf05aa690905a8bf0c05a60b0805a43f9e056af0ba0563ee9c055b94ea05507aef0540afd10533fba60529ce7f0524aa2c0506ace1050384570500254e04fa6d9d04e39b7a04e2808904ddb57304d064d104c05c3504b2a8df0499b2c104943b9c049176ec048503c8047d93b6047295a70450d573044d2a6104378c04041cbc31040ee78f0408fbf90405c0820402104d03fa650703f28e3f03eaa8bf03e0944c03e0152903dd8c9d03dc30aa03d6e65503d0e89c03d0d83403c175d403be42c303b959fb03ad58cf0371cc9a0351243e
  | 7, 2 => 0x8d21a8508cdc9ff08c04d1d08bd92c008bba70d08aa557f08a89c39089f8802089658ad0895d519088ec9d5088b9c37088669570883b66b08827ce6086df8bb086835270845510d08438de3083352fe0828fed708198c9908161621080fabe2080df7c008028ac807fe25ca07da417207cd620307cb813407c8d1c207c6446507a2f7a007983db607957a08078e9574078cc032078c5152078902d30766c93f076287e407609fd407540fce0737effd07341fce073325e0072330e40708ea450702e55506d21fc406d1977a06d133fa06ad2a0b06a8a87706a21a960694c235068d4b130687df06068582340682030e0672c3e8066f5b8a065b83bf064d359d
  | 7, 3 => 0xba5a4d20b9e265e0b9ce2960b9899110b87a54f0b7770420b6fa0600b619aaf0b56d81a0b5513b10b32932f0b2d9dd90b2284d00af1588d0ad79ab60ad0b8df0accc1990acc9fe20abbeaee0a9e90590a9cd3050a6bfc7d0a61674a0a5db90d0a5a9dcf0a49c2db0a396b950a38ebc80a200d4a0a1c88f40a103bf10a0b71d40a0a894309f7460b09edd58509d41c9d09d400d109c81ff709ba7b6609a9e36e099aa7e7099008e7098a34cd098791bb097f4255097a668a0975e90a0971ca1b09646595095537f90945f34c093db6800933d49e0931d26309309eed0924f53909213d850918ed400912ab7509098be508f9093008ee83a708e5089808da97c2
  | 7, 4 => 0xf5e8c8c0f250b2c0f05699e0ef2837c0eeac9300ed51c0e0ed4fd100eb15efb0ea73b9b0e82fdc10e61175a0e5b61820e5146400e4fbc360e4dee2b0e41de8b0e377fd10e375c160e29a17e0e063d670e00833a0ded9b600de050250dc5d9140db6ae630db0d3410daeef0b0d9a8f580d8f4d4d0d8687440d8247cf0d6a41550d6773300d4c96070d4b6ee40d4180e80d3c03aa0d37803a0d31a8270d2f75e70d197e5b0d15891c0d11308e0cf5256f0ceaf2070cd494d50cd3e9650cc5da7e0ca723300c9600b60c8fcf4b0c86d19d0c5be1980c59f7b60c578e490c4cdfcd0c2ff16d0c2d1daa0c158cfa0c1531220c00178c0bf0773e0bd00f4f0bae1456
  | 7, 5 => 0x13277ab8132601ce131b09ef13116189130696cf1304de0312e4a74a12e220cf12ded9d712a6ab2412a62bda1290e85012895f391288b046128628ed1280a9ed127d3d8e12778f14123e706b122391de1218d9d31213e25411ba8f1211b319ac11ad6802119e2c7b1194d57e1182f0f51182c6e91158bc8d1154b5021123020c111a61ba1117f30011154bd010ea986710de895b10ccf6fa10c9a576109959ad109879331096e6f210931f54108dfb00108cbea210873aff10857f00107e292e10709f97104dd56b1044947410391595100df2690ffd599a0ff1ca4f0fe704c20fd8b3870fcf05c80fb89c5c0fb5a8b10fb57c4d0fb172a50face0c90f9f8c4e
  | 7, 6 => 0x16f1fadc16c7550716b9f9ab16b942b416b303a416a0d74d168f70151689d93a1682538b1681cb891674e95d16749e4c1656f99b163c61301635ced6160d76941607502e1606bed515f076d015eaa8c515e3d4b915c20c2115befc2915b9658e15ac8e7e159e41e5158dc6c71585b988157fbb2e155cc957155737d0154ef3781514f6121511ee631502270914fbddd214d1b9a314b7c4bd14b662df14a63cdc149bd0a3149a4ea114887efa1481d693146dd678145b12dd14526b4f1441040d143441dc142e49d6142d19c6142837061425a526141524121410a821140984d713eef65413e34d8013deb8c6139f5f971370950c1357233a1345c7c51332ca01
  | 7, 7 => 0x1a9b0e7a1a946ce41a8f1e5f1a70c1481a6bf0781a6b10fc1a583b2f1a41add11a3f53a11a3ab94f1a2448241a21454a1a1673fb1a0fd8341a0a201f19ed676819e4b477198dc9d619880fa919870eec198257a319792341196c97d41967b4c4194d1ac7194a9f68192f3fd61929eff6191c88071917e944190e7d63190909161907eea11901c3c918df0ac918b26e2218a8008518917f9418828941184e84e318291c50182077a4181cc8c2181b6ec81816319617e17fa417e0543f17de058417dd2bad17d2637517c2485d17bd685317bc20f017b900e117af59281783d36c1779933a17729a95176707ad1747ce40173b557617155ba216f8c3a616f66d77
  | 7, 8 => 0x1e9561b91e85d81f1e7df9bb1e6d8bf11e69adb71e55729e1e4f982e1e4f8fcf1e1b2e8b1e0058df1dd9276e1dc7c5df1dc2a24c1daf1d221daa88951da1811e1d859dc01d844cf21d7bfcf51d69801d1d64beba1d2962ec1d225e6e1d1a31a91d1577801d134ea11d05f3ec1d0231b31ce2761c1ce26c131ce0dc011cbc7c481ca1fc5c1c9cc1e11c9476741c4ace631c3dc4361c3b866a1c1695531c0377111c02e4e51bf4d3fb1bf4b44a1bf05ec01ba9074c1b96e8611b8c8acb1b77905d1b653d0d1b5aa7ce1b52fff31b5005df1b142d5b1b0c122d1b0862971b01564c1af8c3981af585161af0de741adb9ef91ad088991ac9352a1abb734d1ab69437
  | 7, 9 => 0x221d14c8220e8aa6220158c0220099e721fcd0dd21fbdc2d21e8b6a621da66e821d7edd521c27e8f2199873d2180ebb221701c6821677a512161cccc214525f5213fea01213b8299212bd5322125b1672123caf621125065210940e420fa4ce020f7268520d1d0a420b6d828208cb324208a4d3e206d00e3205de9b42059c65c202d9691202745e32013111e1ff874121ff867781ff253b41fe9942c1fdf325e1fde3fe01fcef5c61f90ec081f8c9a121f85a8061f8294af1f7a48501f2f304f1f261b201f25c4b81f1711b31f020d2d1efc367b1ef5da801edbc3051ed593121ecad99b1ebc9cbe1eb4212a1ea89fbe1ea7e76f1ea0a4c31e9a33da1e99e720
  | 7, 10 => 0x25c57f8825b7586925a5a00525a2fee725a22a7f259918d02586cd1525865304257d279f257200952571cc68256c50fc25651281255eaa50252ce78024fd1f6c24df9f9524d4bca424d0b13d24c4815c24bc32c924877c36246d80c3243fea49243fc645243a18c02430f6532425c4772422aaa3241a19e723fdfadc23f4b53323efb98523e18cd823dff6a623d298d423bebf2123b7752d23a8da942399309c2380f572237b121b2379a87f2371f15e2363757d234439c9232fdfb7231faf732305e8be2305e2852304dae022eef0d822a39c5a229e4def229b1a9e22971076228c8ae22270d8e9225abb94225763d2225227cd223608c2222eb6b522201663
  | 7, 11 => 0x293af780292ec3ba2920d6ee291eab7a28f8e7e628e6c93828e13c0c28d0b9a828acf73c289b7f93289b69732896304b289037b828899da92885da4d287e885d287debf928717f1d2870857728668bff282ec36b282e0aca281da14c2817f98f2803e48427e6402727e2b6f227c93ad127c1b6a527bf8f0327ad1bc62794709c27872db92761c81c2749cc47273c4f3c273446c72718302f270591c126fc51cc26f3c2d426df479926d06c1026c8b5c626c8057926be4e0926b8bfe526b6092926ab2cfb2699ea1e267168262660d5702651f473263a12fc261e0d30260e7d442608ac4426082bab25f87f7325ebd67325eac4a525de34b225cd4ba525c7bf3b
  | 7, 12 => 0x2c595b162c498b2b2c39acb42c35d6762c0d41422bf922e22be357312b9f72c22b9deebd2b917ff32b85f8632b84ea3c2b811fed2b7e36a02b73b5672b68f2ff2b67fde22b56d4512b54871e2b53e7822b3e9fc02b3b834a2b32a9b92b3290202b2f03cf2b08aee72b070f5f2afbe5a92afb90282ae3339f2adf8a5c2ad101ba2abba3112ab68aa92ab0e0152aa620e92aa184d62a9ff2af2a9ac7da2a88612a2a7a04d92a71985b2a6a8d172a5f79ad2a5e40282a5af2ea2a4c4b0a2a3e98622a335b0a2a20277c2a1cd3222a14a1692a12e8b729f3938229e3d32f29d7483d29c9cb4929b7a5ed29a451e029a256b92984acd3297400f82971cc9429688374
  | 7, 13 => 0x2fb801572faa7f832fa0d4092f9ebac62f8a59b22f8816892f7c55e72f7b6cba2f75dc922f6ca9782f59bd872f2b2d7c2f27ccae2f14219e2ef590472ef501342ed611282ed0ead62eb036902ea6e4492e807d002e79a6882e7449d82e65c3952e5a15412e5969022e46958b2e33aa722e2ecac82e28a2bd2e1a16992e11824d2e0e95bc2dfd8d012df05a092dea309e2de0fadb2dca65fb2dbb7f932dba570b2dab107d2d91cead2d89d7982d7f30292d7eac952d75c7e02d4b63a22d3b57e62d32fc492cfe05ad2cf64a5f2cf45da32ceadb072cc710002cbfb75d2cba5f7d2cafca952caaf0f52ca863242ca409f32c8637172c8171932c74331b2c60eef4
  | 7, 14 => 0x33be834033ba360733b8069c33b2c29e339c7f5033902a3e33901720338929b933725b2e337098c0335987b8334ba61a333c7658333bbe1c332b6cf03326806b3320574d331278fa33036e7132f5b1f632e8b81232c69f34329dd293328aacd032887c6f327951d1327706ba3260b7ac325af17f3247800a32423055322057b631ed32dd31eb022d31e569ab31e1e8f431df824c31ceea5331c427d73198fc40318e383a316e3c87314b76b23142eebf313e0f89312ec516311656bb3113942430ffeb4730dae18130dac11430d3ff1530b5147d30aefd9e309c69a1308d223d306caa7b306461c7303808fa302f8f99302a880b302a0ae32ff0c8502fd4ace7
  | 7, 15 => 0x3705812c36fc687836f2504936bab4ca36b9fac336b95cf436b623fe36a0ff78368e6c5f3663445d36607174365eb72e3651a62f364e290836419409362a41203629f56a362670f83623f20e3620a03035dbba6535db239335d7765e35d192ad35cdfdea35ccf2f835bf048835ac22d835a99669359ae37e3592f584358231293574f68835747c403572de9c356e12043564cd083548a1e83545db6c3537df6e3532e67c351b3eba350e8d4335098d5e3509393734fea1b034f37d2134d143a234c730bd34b3dda734b33e1f34a173d83487b4ef346c0f7e346824cf346473883459aef93457b9423446887b341c5d50341b3ab333f8bf9833e1110033c0d8fd
  | 7, 16 => 0x3a530d403a1f1d1f3a12271c3a0cfab33a0936c239f7320a39f42c1539ddcd2039ca9c3d39ae918a39ad638a398b1c6a398091993977cb6c3975218d396ea307396aadc8395f96ae39591bc13944bdf9393fefff3938bd68393703223935d5823929bb1a391718b8390d530d3902415e38fe97de38e99df938cd6f3938ac10fc38a96f233899b8e1389505f638879a07387aa2db3870fc4e386da0673865c14c3851a76a384d427c384c197a3849e4bb382d8f77381e27603809d1e03807062b38019ffe37f6dad437e3137037e008e337dbfef837c1649337bb3b2837ad3d8f37808de03779bfcc376f62463753b494374cd303374bf4fe37300536371be021
  | 7, 17 => 0x3d8f133b3d6f2a1f3d6d6fd93d5db2783d4d45463d38ae153d32797a3d1bf2473d1bc8603d084ce73d03c2b33cdef75a3cdd86b93cdb8ba63cd921923cd54ec73cc98e253cc314d03cb7623b3ca4f86c3ca233863c86dd7e3c83af333c771e663c6fe5103c5fea2a3c59c13f3c4fdf293c46eefb3c0964e83c05e1c63bed95723be59f013bda82af3bd403863bbb8b303bb02c833bac8dae3b9f59253b8ba3563b7006ee3b6671ed3b62a3043b5fe5fb3b2a790d3b22fa393b16298f3b1437703b0baa033ac044d03ac02b873ab854d73ab24f0e3aa9848f3a9cdd1a3a987e5d3a906e1c3a8e31643a8927f03a8916763a842e223a80be0f3a5a5ec53a573108
  | 7, 18 => 0x4115d6c74109df9d40fd5c8940e6327b40e06b1a40deba3740bd4a35408d53e240811af0407d5bb2407b21bb40727651407124fb403aa2ec40343288401c0bb8400b1532400633023fe1dd833fcfecc43fc308d13fbc80243faa646c3f9fabee3f7d44603f73c4e33f5b35893f53e8783f36e8fe3f361a423f282b1d3f11611b3ef2c9303ec5e1663ebf5c103ebe395e3e9bf4f73e9204e53e90ed513e8a84b03e81c75e3e682fc53e45de773e4191e33e3a6ae73e3948983e2aac253e2a98cc3e294fff3e24e9a83e2424c43e22f7d83e1749ac3e1624123e1439d73e0f49733e0dd0ab3e06d8cd3e066e433e0108f43df9cadc3ded95d93dec83643db743a3
  | 7, 19 => 0x451526ee450f98eb4508ab2444efaef644bf6ebc449fb0e7448ec9574488eff6448677754482151a447f5f9c4479c3844476dde0446cd0eb44656a0c444f3613443c3cc74421a80f441ced8e441595d643f9671443f8d80a43f8662a43c2fb0343bdc42543b8b70e43b3b11743a8dd2c43a70ae543a5743a43a4a893437f917b43512912434d3af743414496432efcf84328f2a342fc4e1d42f4ef4a42ed00d242d94c2d42c8310742b870d04294cc184281d551426dd9344266f78e4258c7cf423d3c4e423aaae642334ca54222f01b4203092541eec1fc41ab85e24197cdb1418491fc4184918f4183d8244176e6f1416c6ac04132cf25412aaad7411b3e6b
  | 7, 20 => 0x486466fc485d290d483e6d28483bd1334831d6fa482de4204808953047ef23c547e1b50647c65c0e47a9062e47a379854799623f479405e3479318f4478f50af478d1440476e0a9b473b00e6473a6d9247308869472579bf472243594716e39647124188471064684702e8f446f9f40346f3f1d646ec16d446e5d29f46d9577146cb38cf46b09930469d19a04697f60b4691b3084657dd6f464f4da14633febd4625ce224607b6bc45f92e7345eb8b7045eb319d45e12de845d63c9845d5b36a45b3e40645af4b91459ded53459b34fa459a7aba4598d9b3458c1b08457ce102457b8ef145750b40456621344561370c4559b20f453113c3451f4596451a90dd
  | 7, 21 => 0x4af127494aee95694adb20da4ad744f84ad4adef4ad286cc4ac781234abaed754ab096b74aaeca474aa74b354a9d6a764a8e4a264a7bc5794a7975864a7269904a6b64e84a601d464a553b434a5528784a4e59f94a43c5f64a41b4d34a30c4714a2c097b4a2198354a13c16a4a0a94454a04c69849f1948249ec05f449e6fbf449ddd0e949da573b49d837ae49c58c3f49bc18a349b03c2b49a68b81499b5245497e8ab7496f2afd496e59f3496d8ee3495d70bd495a2b5d494f2cff494f193049493c13492a2f2d490b118a4902b9554902860948e29a9c48b7e811489e7dbe489cb018489636af48948327488797854886f03d48711f7b4869a69c4864f85a
  | 7, 22 => 0x4d28ba8f4d2885244d20604a4d1a63024d1a00c74d19e5974d194e6b4d0e53624d0678c84cf01bbb4ced57874ce69ba94cde4bde4cd1a6274cc9e0764cc8d41e4cc021bd4cbe043c4cb59cef4cb2d9fd4caedb654cacc4fc4ca9aba14c9ad3b34c980e0e4c924deb4c7f88724c7ed7754c7d48184c74d9df4c3d8b974c3d34a84c36b62c4c3481e84c3307674c1021324bfbeabe4bf402274be6b0d44be3d4274bdde6554bd380b74bd0eb074bac0adf4b92cec84b90d9ef4b8ce4b04b7d8fce4b7b1c284b6fa6144b592c874b550f714b4480574b3dd80c4b3d98884b36c4a04b3414874b2cafec4b2460544b1aa5954b17c2144b0cff514afc9a304af763d3
  | 7, 23 => 0x50884a3e508168075080dbd3505c8ce35051ca7b5047705c50448b1c503e8e90502eaa45502599394fddcc1c4fdbd8854fd43a464fbee6764fbcef414fbc89ff4fb750c94fa9f21b4f961a4d4f94cfd04f6b3fb94f68bd364f5a6fd74f47ef4c4f36880c4f0a1a614f0819274ee7fb2b4ee29ddf4ee201a54ee1a3464edbdb8e4ebb8e4e4eabf50f4ea2fe414ea1d19f4e828a574e6925e34e68e09d4e666b4c4e42782b4e40162e4e2ff7f04e2e2ce84e1ccc4b4e162c9e4e10be834df6d1214df00e084def43ed4de363084de1bf624ddc293e4dd4e6244db991244da41fa04da171e74d8562b44d8440ef4d7df7ce4d6f67994d5415874d4ce3d44d2efb14
  | 7, 24 => 0x54295110541b19695410031f540efd8e53fc92cd53f8e5f453f2205253f160af53e480d453e05ed253de67c353ddd8b053cd319353b9c252539e25065390ad1953878570537ad372535d66b75359b3fb53561912532862f053272c7c531d98705302965c5301c4ca5301942652f219fd52b1d9c2529f929a52751fef5271f78f5270f6e452368d0152242f62520b52db5206b0a251fb152a51e1ba9751d0334e51c24eaa51bb968e51affe5e519d5d62518ce16f51844103517cc74f51726d4d5154e83451506d7e5144eb74513f899f511914bb511553f8510843e451004d2d50f73d0950f4e59f50d50cd450b5442c50b530d150af841c50a374335092b154
  | 7, 25 => 0x56e3ad5756dc016156d76f9056cabf7a56cabbf056af60d256aa0645569e151f568b2482566966d956691898565a3d775649c1b15646190356415b8a563a36375638135156337c84561e172c560409b256020f0d55fd98a955f8209255f262bd55e3586255da10be55ca845455c348e955b676e055b28f3855a973975593c9de558493205582580355784b9c556da6c755627fea55590dfe555672e1554258ff553eb09b553ccb0f5539a68b5530cfc155204f805518c57f550ed8f555055c335503c38c550243ad54e78c6954d197f454b718e254aaacd354920a8054909c70548cc5b5547f701d547db4535466d4b054652d6354552b86542bf39c542a9fec
  | 7, 26 => 0x5a107d755a0fd82c59f31a5b59f1917d59cb464e59cb15b459bbf94b59a03a3d5992e51b59825239597460c8596d1b56596638c0595c2f3c5950fc4b594d14f959453339594090be59342ccf5916f36a590bc87858fd783258fd276758fc5c9c58f9f4ac58e8301f58d923b158d6963f58cb110658b5a95e58b2f6ad58a0de18589b9a1a589122cd58832e415874c9ef585b32aa58543af758509790584b455c5827cd6658224c155813abce58039e4a57f89b7457f1606e57ec45ed57d590a857d2034457d107b557cfcfc857c7823d57c4765b5790cf04578e7901578258d0577153eb576511a957498f2857378c38572f6f4b5708d88256f3747f56ef7b36
  | 7, 27 => 0x5ceb5e295ce099635cd503df5cc7a5405cc53bb55cc146765cb8464b5c9ba2565c90af7e5c8048ac5c47f1045c46a7775c4539315c18dcb25c0c78c35bfd26725be427545bd5c4265bd2e1685bc6de3d5bc4aaa55bc170ea5baee2335ba41d8b5ba322455b8c45f55b839bca5b6d297d5b66217e5b61928c5b60eb4b5b5f9dbf5b5d46ae5b4d15e35b4c7f215b4948f05b3f96d95b3bce105b3254e55b1b5dba5b1b4a615b00b3515affc35a5af563e65aeb2e685aca5d735ac491e15ac252a75abf23985ab8a9c85a96d7c95a799ce85a785beb5a757c235a67061f5a5206195a3cffa55a2cc3f45a2b544f5a295faa5a24f22f5a2341b55a1effc55a10c59a
  | 7, 28 => 0x607ce25b60629a776061a65e605c2bfe605a53ac60548533604f4969604ca45f6042e57a603a302e6030d05e602ebcf1601c5cf1601bb43c601b56c65fe54eea5faa2c4f5f9d87a95f9b268a5f83829a5f71edf25f6459b65f54b1dc5f3975ba5f2e3a4f5f13a1b05f0d19ab5f00935f5efafe985ef7b5895ef57da95ee0e9d25edf85f55ebaaa545e7b8a525e6d15f35e6999ad5e4575715e2fe9a25e2b0c335e2194e45e1717b35e0fed725e053f7f5df266025dd47c0b5dd275755dc0c5455db7a25f5da496675da2a9675d9b83545d90f5bc5d7ee7f45d71966e5d6f23bd5d6ed9405d6df2175d464cb25d42352f5d2b433d5d1815015d0cbd4d5d017f51
  | 7, 29 => 0x63aba32963a2d80b63775dce6367ce0163631456635ccb64633477f2630708e56302ac7062fec6b962f642ee62ef45bf62ddcc1362d1bf2862bc2e5c62b0a60762af288e62adb27b62ad3d2062a89ff7629b960b628c80ec628be68f628562b1627d29de62626a1b6258019b62415fa3623ca5aa623567bb622d0e09622c5a996210c1b96205d88361f7222a61d9161e61d19e6d61cd3fa361c7627361c65e3561c3c40361b265a161a59074617a36ee616dfee361652a28615fa30a615159d76151516d614561e7610788a560fd5a8260e5b79460dd91ac60d6c19560d3573560ad645660a462ac609ba710609ba3ab60958030608f820d608f010960880811
  | 7, 30 => 0x677efbbb677d101467796d5c6772bf2167712c07676cef0a676ae4a96767de4a675290e6673d759c672b40c1670425a9670257fa6700f93d66f87fdc66f5077866e46e6666e04c8866dcb78966c7c69766bb724e6673126166650b9c665fbe6d66596ce56653a3d96650fbbc6640f86d6625159d6624775a6603f64965e93dc065c791b365b9e4e565947a50658fd5736585fe6f657bce9e657a7d486539ae466527640a6522888f651145b26506604864ef0a7e64ec927f64ba9d1364b7656c649f79ed649434126493563e6487385b6451fa3664499c766438425e6437eefe640df6756404482963dad59c63d45e7463d3f46063ce3dbe63bbea6463b21392
  | 7, 31 => 0x6a8773836a7bb2e16a74f2846a591a816a4ef8b06a4ef3626a4b76f66a402a3e6a38ec4f6a2d75566a22bee66a161b4269fdfe6a69f621f769f45ddb69da458569cae70769c1e80369be267a69bc6b2669b827ee69aa60c36998b7a969904ec9698f8f776985d502697bee1b6974934769742fbe69716f05696fc92569548d24694eff3a6940e9cc693e0e7b692de63d69273a416915d84d6908484768ff83c268fcf56368f8d82168e6a22a68e6746468ddca6368badc8d68adb53968a3fc9b688c5c72688509b6687c0e71685624986821124f6811ca1f68038b1067e20fe067d1992867b2fdc567a1484c679e3ab8679c455967977d716782bb7c67821bad
  | 7, 32 => 0x6dcf6dbf6dc0b0506da289106da035b16d9d33716d8dd8eb6d72199c6d5f6dd16d567dbe6d4f0de56d4d3e786d2744a46d2430ba6cfd717f6cfd6f286cf613a06cdf4af96cb901196ca5bfe46c9918746c5e9d666c4a4ff06c3d6c836c3afb436c195fe56c07ccbd6bee9c076bee0e686be760056bd541576bcc8d236bc2bf366bb6e4266bb684a46bb616576ba70ca76ba34c736b9ca6a46b8cbb396b78b4ba6b6f4ef26b58ac7e6b515a5c6b504f2a6b45dd4c6b3af8516b2e708c6b2864856b224c896af8cd276af0fd6a6aefe1a56ae8dddb6ae415186ad93c0c6ad5748f6accd4e26aca05646ac987926ac5e7666ac4e77d6ac0491a6aa9d6126a8daf24
  | 7, 33 => 0x70f7e4ed70e541f070e3dc6970db175f70cf885070cf873f70c305fa70be612170bb007b707fa669707dcbb8707653cd707543f17050cc06704e472a704a6590703978877032d0ab702759d9700eb7ac6ffe82386ff14a9a6fec830e6fd9346f6fd038096fba4a536f9d17036f99d1ea6f9816ec6f7696206f5e6e4a6f508a4a6f4576b16f2eb18f6f1afbe56f1a97ad6f172c546f1509bd6f14e0f76f0dc3bb6f014b916ee55b736ee52c866ecf3bf56ec93c686ebfcb176eb17b956eac48236eabd4e56e7696f56e74f2986e74d7686e7408676e73d1506e631f446e5a34d56e550da16e479ae66e3d60666df1abd96df0fec26de5196e6dd473296dd1191b
  | 7, 34 => 0x73ff5c9c73a9b83673a86ee77398bb7d73944620737229507371dd967370e283736b23c97367d9167365dee3734c9f767336ca98732cb95173286417731d845a7318cf6c73013fdc72f0dfcd72df806372dc9b3e72d86db472d5d47e72bc21e472ba3b1172b1806372ab5f4f72a340cd72929647728a2c6b72800926727f3775727e079d727562f7725c9f157255cf7c722f623072110115720785d27206812871fe46de71faf0d171f73c7071f2bb8171ebea7c71e5f7e071e1c61c71d23d3571b319b071a437ce7197b2e17183ab2f717d774a717845627160043b715db15b7152b6dd7150432e714c545b7147cec77135fb6f71234f08711403f8710fb162
  | 7, 35 => 0x77478b1177464bf5773236237730c842771e3820771e1c4177188e517715643c77012f0a76f1123b76ea9c3776e4fbfb76d0c1e376c902fe76c34fab76bbf7e376a8ae26768d3e1e768b9554768a8f0876883f0f7685a3e87680badb7656ea55764a298a7647eb127645a7787630f08176010ff076003e8575f11b6075d98bd075c92bc175c5f8b175c0145375985b987590a84d758c4baf758859847579e848755e1631755497e57545b33a752b753175187efb750e8dcf750e32d774f44fdf74e94d0974e27ce574dd2a1a74d692d274c1b94a74b833d2748985367488a19474730a657471bfb5746d4f6b7455c33e7438a39874381a627436601c74125043
  | 7, 36 => 0x7a2788177a0ff8877a02aabd79ff987879ef6f1079e86aa179e7628279d94eb879c95e2f79c81d3079c53e6079bc3e8279bb6d6379a9ddf479a45882799ec6d3799b0f3d79716f92795defdc795984b57952a44e7944ec227937a53d7922799579200ff07914ced6790cff897903f0e578f819a378edd80778ebe05e78e3f32978c2f5cf789e7b0c788a7b69788456477881ab04786dfc59786a66567860e639785ddb12785978f07858dcaa784926d37836797478355b03782718a1781ee0f3780ea2eb7804ac367803e34177f91bf477ed3bed77dfd53c77d80d1677cbd18277c16df677b45ddb779a8f9a77863a78776fca41776e799377540ede77496a09
  | 7, 37 => 0x7df49ff47de5e2f37dd1079b7dc7732a7db3707d7d9e80da7d9751727d9429127d87996f7d5b202e7d4f9cdb7d4a419d7d0c8cbb7cfb3c127cf720fc7cf70da37cdaf6b17cd3c63a7ccd7dcb7cb55eb97c9f7e7c7c8d51b07c7e34617c62ebb87c56ae4f7c3c94fc7c2dd0197c2d2eed7c0522ec7beb5b9d7bde17317bd8a2127bd6da417bb3936c7b94d03d7b901b097b73fbfe7b6ea85d7b62c75d7b46484d7b3759e07b36f6787b3627067b28e4477b2874407b235cc07b1c54007b04d49e7afac6a87ae670257ace14b67acc2fde7acc1eb87abd3eca7ab821307ab727927aade3e47a927d627a7ca15a7a6bf5b27a4dd2b47a451b037a3016097a2c5ad2
  | 7, 38 => 0x80eeac1980ed68f380e3c6c680e36afa80db4ead80d3e75480cd1d6080c5100980b4f63780a4e2c7809d3ff58077f7198071031e806c43f7806943d1805bd80e80576af3805199b4803de5b1803b48608038df978032d81280231ba0801b2c617fe4d8af7fdc4cc17fb1a60d7f9934147f8f91e27f89bf0c7f8708fc7f8349fe7f7faf457f7cb5047f74630a7f6c93bd7f68323b7f348d087f2619507f1dbf9e7f1a8fd67f057ae17eee8de77eed37017ed6ead67ed0a91e7ec9c7b37ec250027eb870de7eb814087eb41dca7ea436517e9acbe47e9642097e81ed3f7e7424c07e6c32297e6b005c7e5eb0787e3a6b087e33dbb87e1b01e17e1ad5ed7e151cff
  | 7, 39 => 0x844d3132844b56f7843e65c48428a1a98422c729841ff6a4841e33b9841b45668413e229840a61a283f3c8c783e19bc583c6f80d83c51d2483b647ca83b31a7d83b23af883ac33488396fb728386f47f836fb0fb8363c3f6834bdbd48342e1458341e6cc833dca22833be79883324e8f831e58878315c732830624eb82e7ea2982e77b7682e42c7f82d30a0c82b94e7b82b6236a82b183cc828ac9e382861c1d826565368257fb398236f38f822b0cab820cd8fc8203d88381f9b0d781ccfe45819c32b2817c43b3817986fa816d22cc81573a698157242d8147aab081447e1d8130b7408130b34b8128f3f38128a6b18115682e81149440810c27ac80fcaa61
  | 7, 40 => 0x877e346f8778745f876e6b0b87676ab48763502a875f374e875b92a987567512874f8de987448818873c288b8737715887276c6e87257d26871f3bfe870d7b5f86fe4bd186eeafff86e90fc086de67ba86d9bf6186bddedc86b04920869bf27c868e67f0868b66718687e48e8687ba56866f4766866eb0a48669f43a865c8e32865860d186489b9786453eb9863acb77863a3153862c97c6860f74e385fefde185e7ee4185c93bbf85bc688585a4cbd18597ada68594d674858e9a8c857aead48577d8858574e552856ac1e28564d4d4854294638539b2dc8536feea850f3f8385079a6385048bb884eb872d84937bae848eec4d846faa3f8467a9d18453f5e7
  | 7, 41 => 0x8af19b8f8adf88748ac6e1348ac1d3288ab660298aabdd7c8aa5b41d8aa2abe88a8076138a7535398a6b5dbb8a5569018a2c7b6989f3be1789dcda8889d569fb89d4996d89cb9dc289bf680789bedb5e89b8b80d89a3748f89934ba98992012989885b40897d0b8e896882dd895dfe56895813868952d794894e9e1a8945ac3a891c294588f50c2b88ed1fa588ddb23a88d4431e88b87acb888486d1887c2bf18869664f88624565885bec338855f55e88522a6488505af7884d3146884c888b883db4638838fbc388337437881a721688195dc188138a328812e91f880dbdb587fd64c487e4d7fb87dd26fb87c93d7087b698fb87ac698987a82a1f878389bf
  | 7, 42 => 0x8e0923478e032ec18df518908de7e7f48dd613028dc869d08dbecb828db8379f8db64b228db296278db00d7e8d9ebf6c8d8425078d7869e68d4d0ca68d437f5d8d40c5ac8d3bd3218d145d498d0f09468d0214918cfc5fa38cf249c28ce6acb38ce5f5868cdecc538cddc6e08ccf13918cbb13f68caa9db28c9493468c9030668c851cd58c83f89b8c839dfd8c7b7f7b8c5fd6378c50b5c68c491a168c3afb688c2b23888c0f8f5c8c095adc8c0605448bea21d78be93fc38bdc7e198bd60d088bc2f73f8bb1328c8b8bc8538b7e8f3a8b7e5d818b793b1c8b69ff958b620ec88b5be9dd8b55b5f88b4159a38b40d7fb8b1bc4488b09a2dc8b04dcb88af2be0a
  | 7, 43 => 0x910a752e9103db5190f2ef9690f0a43990dc6e3a90d96db890d0378190be542290bda49790b4fd3590a170f9908d554b90830544907751c890770b609076eb639061903f905c70fb9050b5da9036f75f901ce25590113c01900e35ef8ff7c7b28fedd4588fced5ce8fccc2048fc23b448fb718478facd3798fa4fb548f92ad8e8f86862d8f7bf8f38f6d04c48f683d7e8f648a5d8f533e868f4ddcde8f468a9e8f42b40b8f2901ba8f215ec08f088a868f0657718ef837678ef0bda98ed6728c8ecc8e8d8ecbd7548ec7b0ec8ec451bd8ec351418ec052328e99f7f88e9072808e902fad8e5910f58e56a9758e3d634f8e30991f8e29d7d78e26e5f78e228ca6
  | 7, 44 => 0x9489f60f948722919476bea794603ffe945f6d9c945db6579445b554943a86b19428f2b89421764c941f45fe94188e45940baf2d940b257294082bf193ed84fe93ecc45793e29c4493dc1d7d93da0a2093d1e25693b9b49393a98caf939c8143938b73e293726c60935f6e71935b513893593a8c9350940a93384e8a9328fb6492fb6e8992f9ae4292dcf08392db9ffa92c159ca929274fd92890d2d9274a528925aa1b39242763792408972923b94a0922628d2920e89d291f6280391ecb7d991e805b791c994b791c36b4c91b3d82e91b1ec5e9181eff09180cfe591687ba1916040ff9155273491497598913ca73491248d7d911bc30c9115af43910fec12
  | 7, 45 => 0x974a5a39972d529c9728c2da971c5399971839ac970bd5bd9709918896fce5c696f4423d96f0963e96f04a0d96d0132196c7177196c5104b96b25614969d7c8c9693f7149681d8a39677bd2a9676f62996730e929662c0bd9660587196517699964ecda7964c72dd96318680962a53c4961cab3596134b2696109a7e960ad67195dce18f95d3ba7d95cf62b695ce09fd95c62ad995c3eedb95bdb7e295a98430959ee858956b6c6c9561d3b59559c7679556de6895546bd095522fc3954c1bfa9541a22595384cc5952d57ed9522500395128dda950f3526950529e79502801694ffe11f94ca9ff794c22cfc94bb564594ad7817949572c094945a099492ddb2
  | 7, 46 => 0x9ac99b499ac662ef9abfabdf9ab8455a9aa8ebcf9a9d4eb79a9ce4a39a74fbb99a5a373f9a4707359a43ff869a3d974f9a399e549a3963a49a25efa49a24b0be9a22a62d9a1ec7f199f7654b99eeacab99dc033199bb987e9986c4ba9967d5fd9944d26b9937be1a9920f1de991ff61b991ca95b990ffb6b990b8d2698f75e4d98f5fe4c98f04ae198e6362d98dcf24c98c6859298a4197098a2066198a0d984989a8eb0989a6e7d9897bb25987ee8b69874b75a986e80b79851bf229836ef269832fbc79832ad9798196824980954bf9805a3e197fd6b5a97d2aaca97c857df97c7f16797941ecf9785ee34977abe1e977147d6976de83c976ca5fd97680ef1
  | 7, 47 => 0x9e36b0469e33d4ec9e1228a69e08ec0d9e08ec0a9e08b2919e0665df9daa7bcd9da25e409d70937f9d6869949d6250469d4d09999d48cf459d4057b29d1c0c8f9d185a189d14d1f69d12b9ba9d11ea489d0f1b609cfcfcb29ce83a339ce503cd9ce2885c9cdc8e519cc669519ca6e41b9c93e4729c8fa1819c89e7f89c8456499c8088b19c7f2c819c6d66999c4a9a7a9c44bee19c3e0b459c3461a49c199fbe9c12dee89c0be2229c0a3ca09c029e899be8475f9be03f429bd4a9df9bb392f69bb14be99bab3d6d9ba4cf5f9b9fbf819b5bb1f19b5baa0a9b53791e9b4a7a419b0322549b0132a19af07c7b9aeb76b19ae8c2cb9ae77c9a9ad9e68b9ad5b74e
  | 7, 48 => 0xa23345f8a2328996a226f57ba21667e8a214873fa20c5869a1e7ef97a1d1a3aea1c22db6a1bcf586a18ed7a9a1605bd4a14856ffa13530fba11d0016a116a24ca101dc92a0f982e0a0e18795a0ca5129a0c6eeada0bf4597a0be116ea0ba2447a0b9cb73a0af910fa0af3d64a0aa8b07a0a58af5a09e1344a093d74aa0881b37a0855b69a081f3eea07a564ba072054ba06bbb55a03bc59da03a73baa0230024a022680ca01eb4169ff458839fc086279fbd4fc19fa3366c9f892c1d9f607b5b9f439daf9f374bf89f0c24059f0572e49f01e0d19ef0436e9ed629319eb2adcc9eb1c3c19eab00239e99c5e79e99574a9e7b41be9e5912e49e54cbe69e469a26
  | 7, 49 => 0xa5f16450a5ecf5e0a5cc4276a5c9d486a5ae1eb4a596fabaa56665aea559da9aa54ef55ca5447680a53f8738a530e5c9a50155e6a4f18a74a4e92ca5a4e72ef8a4d4300ea4d35194a4be6ba6a4b7b929a4a067c7a49a79aaa497a2f7a45c0285a4585e8da4484375a4474625a4414996a4333b0ba42ac53aa4234630a4151595a406231da3fb7575a3f6f2dea3f54c0aa3f3bc78a3e4157ba3de66afa3bd8ff3a3b74bbea3b71eeaa392703ba3902ddca37f1985a365a1e6a34868fda304b735a2fae475a2f2f306a2efefeba2e072faa2abd7d4a2a0d34ba2920011a28e19baa28636cea26b9c69a2669696a263db6ca241a4fda240ba31a23d3a6aa23a90c6
  | 7, 50 => 0xa9621619a9536d8da946f7e0a9374e82a930a090a927f774a917ebcda90f5829a902c6c2a8fcb9a5a8f3391ea8ee3e95a8d53a84a8d0e661a8d07615a8ca7341a89c906ba888922ba86f46aea86c7320a86010f6a84c9b72a84135a5a837e8f9a835820ea82d86afa826a19ea82101fba80a6233a7f4e6c1a7eb8b52a7de7870a7db6d6fa7d06981a7ca4bdba7c8dcf2a7c839a2a7a225f7a78974f5a778c454a759c07ea73ad08ca7352dc1a73369e3a72b3a68a71daad5a7153f15a715035ca70aed3fa6ff0d79a6c7a8e9a6b0199ca6a8e286a697cd48a68498dba672bf8ba66aaf8fa66879d0a640a41ca63ffba9a612076ea60fb293a5f97741a5f1ecc4
  | 7, 51 => 0xad13ee5aacfef7e7acf4fbe3acd6670dacb391a9aca8b8e4aca5b365aca4f9e7ac7fd74eac72a514ac614bdbac584a90ac4ee4a6ac477421ac2bb981ac13c7c9ac0f9a76ac0f0adeac08012babfc5aaaabf783c4abe1faf9abd6c965abbac71aaba7945fab94a992ab8b7554ab84c9f8ab7128a0ab5d1858ab5a0dcbab4af440ab49c28aab48556bab377bdcab277858ab1cd5c8ab107408aacb7f58aab8de38aaadf602aa9ee687aa996aeeaa844201aa687f22aa6547cdaa4d43a7aa452991aa246dc5aa229dbaaa1aa807aa0d79b5aa0b2f28aa0163e3a9bb98f1a9a14ac9a99fc019a9984c37a9925c3da987160ea980e1fba9744f92a970193ca9622045
  | 7, 52 => 0xb0ec7e09b0e9a2f8b0dd6cd1b0d8e8cab0d183e5b0c888bbb0bf6537b0a5c68ab09a0a08b086c2b3b08687b5b085131bb07148bcb06d427ab06524d7b044ba39b03b1c5fb02b52ffb0039671afedb434afec201eafdef203afd5efccafcd47d7afb5dacfafb22933af9eea97af8f0adaaf8bdd9daf7e5c2daf6f4081af0ce2c6aedd696eaed822e5aec114e0aeb8f7e5aeacd1bbaea402e0ae9ed6f3ae955f3bae8e3c58ae43e66cae3259bfadfd644fadf473f8ade71943ade70d20add854edadd5c9deadcd7a96adc5e519adb1d04aadb0dd5dada685f3ad91f341ad74bff1ad7290ecad5c881aad543dbdad4fb26fad4740aead4097fcad3a5d5bad1aed5f
  | 7, 53 => 0xb4265a72b40a363cb40748eeb403b48eb3f85316b3ef1ffcb3e147d3b3c9d39eb3c24a54b3b30757b3a41bfab3a27437b3842a74b36c0fb2b3687d88b3686ebfb35d5f0fb3520c41b33c0441b334a6f3b320141eb313de72b3136853b2e153d5b2e0ea4bb2d3882cb2c46c12b2b1414cb2a359d7b29c2d66b28f99edb28e26c3b275c1e6b2623b99b259a2dbb23ccd8fb23a39a9b22db7b1b21e88f4b20248e0b1ea3e9eb1e9f931b1d56b86b1c0d4d5b1b90588b1a461a7b18b2529b18896bbb1838f47b18017d5b177d426b170656cb16a3610b167703cb166884cb165918ab15ab7bcb158ad0fb1514e89b1498684b131488bb1200722b10a5595b104e2a9
  | 7, 54 => 0xb72dd907b72db5ffb71846b9b702a816b6fea666b6fad8c9b6e5a233b6e02c80b6c4937ab6ba5908b6967739b68b64efb68ad78fb6750a00b66db2f5b66a5d36b6622457b646b5eab6468ad3b645a547b63e8ff7b63d2de1b6358400b62da85bb62871f1b6270e3bb6231270b60faad9b5e0fc76b5c4dd6bb5b77e2ab5b4afceb5b461f1b59cf503b58b1f69b581834bb57d0e0db57ba5cbb5784485b556e661b53a878db53755eeb533f09fb52c4562b526d93db5203ae1b50a551cb4fddd0cb4f4ab20b4ddd1dfb4d890c6b4c8bb29b4abb72fb4868a20b4800872b46b6fb3b46a988ab464d06fb46067c3b4603763b45d4cd6b4576ebcb44f35e9b426fbac
  | 7, 55 => 0xb9fd6210b9fb3ed2b9f8d31ab9f3aa42b9eb5792b9cd3fe6b9c476c0b9b21282b9ad9701b9a901a3b9a82248b986be7db985498cb978f1bfb970f444b969e3d4b9695cedb950c380b94d0b18b949177ab93b1a32b9357910b92f5c87b91fed18b91232bfb90f9e2eb8f56b95b8f3fceeb8ea9b53b8e7f6cdb8e55231b8db78a7b8d3c4d2b8cc0d4fb8b97ddfb8b4c543b8a2641cb89f0619b89bc33ab8997bc3b881e5d4b839de42b8132176b811d2e0b8110090b80431b8b7fafb32b7f0e2c8b7eab95db7dd4579b7da53abb7d3822db7aef41ab7a8f6efb7a54ad1b79925e0b77c5827b77b4c79b76cb387b760e134b75d2cebb758a4ccb749d50ab735745c
  | 7, 56 => 0xbe74f9c2be5a800dbe54e56bbe4929dbbe3da4c4be34f25dbe196fedbe16890ebe0c784dbe0a9157bdd905bbbdd673c9bdb23caebd8ef916bd8092a1bd6b07e0bd5c6ceabd575833bd569d44bd54b113bd3b54e6bd0b2b2bbcf98975bccc3fbdbcc749fcbcc3dd08bc46e65ebc44d5cebc2ee790bc1d1430bc0ead06bc0e880fbc0b84a6bbf26904bbf07120bbefa84bbbecc5edbbce6b82bbccaad0bbb190d4bbaadf54bb9f5d81bb92d206bb742655bb73d55abb6bf353bb67b744bb5f66ffbb53be6abb49c479bb35131dbb151e4fbafab8a0bae435a9bad421dfbac15411bac09e9abab6ad22baabce21ba86105bba765521ba506113ba4a8d97ba04d7db
  | 7, 57 => 0xc2a3297ac298bdd1c2843e95c281bd36c25db730c24e86fec23b429cc20e5706c2085c6fc2084a63c1fec366c1f7f2dcc1a1f633c18ac36bc16ea460c158b17ac132cc01c124aa0ac1200313c10c93d2c1009540c0e86e36c0e7a473c0d49071c0b151afc0ad9bb0c0a94172c0a7fd53c0a3a247c0981a59c06b4245c04efcebc0448186c03dbb26c0355286c02ee938c02871dec00f909ec00ee2bbc00b3d4dbfe5d187bfe3c775bfccba17bfcca165bfcadd86bfc2fd55bfc27170bf92bc18bf8befd4bf851e63bf4a4801bf1f539ebf0a2ba4bf073384befecf3ebefb92b4bef99761bee23ad8bed333a2bec65507be910f31be90e9e0be82d9b1be766b2c
  | 7, 58 => 0xc722c4afc7183362c7147b79c708d5a6c6fa342cc6ddbaddc6d9a3e1c6c9d99bc69e7be3c69c512dc698a4f3c690441dc68acfd0c677c7a3c62abf24c62a8d91c629c73fc624a087c61262ebc60da834c607152ec5f1f366c5dec648c5c5fd30c5b2b6b8c58eebc9c58492f6c5825014c57fd30dc56938b8c5663109c5606b54c55adcc7c54d108ec524134fc51c6a56c5108671c4f17c22c4e6a2fac4d7be61c4cf2a05c4c331fbc49270edc4755f1fc46975e9c4686162c4475fabc4454f72c42e7276c405f0aac3f04a81c3b890c6c3970a15c35cbd48c359c793c35920a9c358794fc33c1f16c3101f35c3016f00c2d9f928c2cd21c7c2b65222c2ae0e34
  | 7, 59 => 0xcb349801cb24d235cb078bfacaec6a76cad5cd5ccac05273cabe2c2bcab6d1cbcab67541caa402a1ca997948ca7f4c12ca546425ca4a0ac8ca2b492bca285eb4ca06b25cc9fb10a3c9f5b915c9f3d846c9e8e892c9d7625fc9bbf76ac98e47ffc96fe6b4c95b1a9dc956066fc93615f1c928cbe7c91d39e1c91d0fb1c8f8b2c0c8f2c84cc8e5df4ac8d081e0c8c9026fc89ff666c88bdcdec885a4f9c87a937dc874426dc872647fc86c96d2c85561cec8434241c83d4d94c837a5b9c8314ce3c825829cc8227824c806908cc802f5cdc7e4a5b2c7dce7d7c7b58e37c7a5f884c79e44c6c78f981cc75e85bcc74f6e12c7497469c7433378c72a8082c7230208
  | 7, 60 => 0xce9afe59ce889795ce8368cace6b0b63ce5aae32ce55daffce2e5755ce1ce070ce07748ece01d926cdfb0190cdefb0f9cdc8ba32cdb98681cdb8e0f1cdb6e80bcdaffc61cda55937cd96781fcd6d5593cd6d1f43cd52d7cdcd4803e3cd43454dcd43284acd3fe66ccd36b8c2cd2585cccd1c0494cd15e7faccffafb3ccee6e7ccce31d9cccce8c07ccce0509cccc243accc52a17ccc274f0ccaf0759cca51854cc6e980bcc67d89bcc476d78cc0fc2edcc0a1f19cbf05c1dcbcbe528cbacd557cba4b9ddcb9e4936cb975c33cb914436cb877e07cb82d94acb7d8f0bcb7d4e04cb76685acb5d511acb5ca53dcb5b9707cb50d9e6cb5012d4cb468070cb3a78bd
  | 7, 61 => 0xd23c8d64d23889ebd2283e1ed21ed4cbd1e39e95d1dfabf6d1ddd35fd1d6f8bfd1cce4d6d1c7e360d1c29575d1bac628d1b1b30ed195e9f8d194a595d190a767d1846669d160c262d15b7c90d120378fd118c1f7d10ff778d10ba971d106a349d105e287d10471c0d0f8ecdcd0f46623d0eed897d0eb3043d0e32412d0d31777d0c0519ad0b92cb0d0b2fbe9d09db2c0d0884855d06fa9abd06f0e94d0390299d0101304d008a737d00843b7d0079568cff94b84cff609b7cff42cabcfd9eaaccfc439c1cf9d760bcf783f5bcf73c5f6cf645d57cf5420d8cf0fe20ccf0a6f0ecf07a581ceea4981ceea398ccee27a34cedaf033ced79efcced659c3ceaee3eb
  | 7, 62 => 0xd509cd6ed4f0f799d4da15bed4d44b3ed4b61f53d4b0fdb3d4a02f54d44455f0d43a869fd41a6eb4d41890d1d4182d04d4138bfad40a27d4d3ff0dd7d3fcff7dd3eac63ed3d3e2c2d3d3c82ad3cb818cd3b61efcd3b44c3bd3afa859d39cc05ad394c8cad38c70d1d3730c47d36c2b26d36a3b59d35f5289d35e167ad35944dbd3571d07d3541a7ad3531a24d34f9306d343337ed342f70ad342b8ccd33e04d2d3231c0dd31e59f0d30cb086d3063d3ed2ee1a3bd2e0f32bd2d954e0d2d79b92d2d5e35ad2d1b7a4d2b65212d2aba678d2a90db2d28c47b6d278270bd271ba71d26c02f7d257e8b9d2559b66d24c6b43d24c11ead24ac501d248728ed242598f
  | 7, 63 => 0xd83c1955d8316a54d81d7e6fd8114742d809fbf4d80039f3d7e768cfd7e5e446d7e2a73fd7d7b214d7bf8d9ad7bcbfb8d7ad4458d793416cd7809995d7666c40d7539f65d743468ed74112a8d73f0427d734ab98d71460e3d713280ed6ed0a21d6e7a459d6d8e7e8d6d828a2d6d4a6bfd698d3ddd69896cdd69581d4d694cd1ad68c982fd6827ea1d65b2656d65829b5d64732f5d640e871d63f4cfbd63f074bd63b8ca5d62f68fbd61b04c0d61a90f7d61a6dfed5fbe00cd5f52615d5db0fbbd5d51448d5cf8f95d5bd0b15d5ba5b61d5a9ffeed5a65f81d5a576d8d59f3e98d58e9e06d580ed1cd57fac65d56895b4d545ee73d5443201d5436b00d5220327
  | 7, 64 => 0xdbbe3bcedbb620e8dbace4cedbab7c13dbaaaeb5dba90328db9623ebdb94482ddb7aa05bdb79602cdb5796e8db4cae41db3dc4e5db3dab48db2a1adbdb27b5cbdb0fe5b7db00be62daf3b57ddae88803dac87343dac1eec0dabcacbbdab95c9ddab5fe11daa45531daa08db0daa03b7eda868036da753f05da517177da34e9b4da2fd49dda254edcda17501bd9dbfa52d9d3059ed9cb00a4d9c9159dd9b07496d98f9349d984ba31d95bb36bd95b6233d92ea3f0d908a1e6d8efac19d8ec8c0ad8df31bfd8d69c0bd8d63aa6d8bf10e2d8a30321d89dfb22d8961c4ad88a9c10d889276bd88137bcd874624dd871e3f2d869cf3fd85670a3d848107fd841a5ab
  | 7, 65 => 0xdf38302cdf313bd3df21e69bdf130c3cdf034095def4a904deee0a6edeeb28edded551a2ded5494ddea768b3de9849e3de97d81dde91cd35de8e6cdcde82faa9de8035ecde7143e7de5a7b7cde584e33de51811ade4dbcd2de498400de49630fde3eec65de3480bcde2fe2dcde236814de15f73cde0db03bde03c3c1de0266cfddef91daddde2f58ddd372cfddbfcb30dd7d567fdd34b1f9dd29ad5edd2587bbdd244168dd22f5f6dd193586dd09945fdd0967ecdd06e3d7dce3a4a2dcdbea6bdcc0b3c5dc91b2e0dc8e32f7dc7a461adc6bdf6adc6418d6dc52b190dc3bedc0dc15be7adc150920dc06615adbf3b568dbe1a6e5dbda1018dbcb2692dbc7f80d
  | 7, 66 => 0xe2099ef4e2078970e1f74cd8e1f35799e1edd638e1e94c04e1e4d452e1e47322e1e29518e1e260f1e1d21486e1d0d371e1cb28dee1b9431ae1ad3903e1a7c6e0e189bea4e16bb0c1e167d6cae1591fade1560784e1555f30e150ad2fe142c0b8e1360107e12f8fd5e12dad4ae12a643fe1173859e0e4ad7be0dc783ce081fa10e065c2a8e06090f5e057fc0ce04ddf18e04d6edde0448e40e03c95e6e03bd2b0e034b207e02ae3ace010dfbae00cfdede001f952dff1817adfeff946dfefc40fdfed7db2dfd0a4c9dfce5343dfca094edfc6ffc2dfbcf95bdfb96348dfb23614dfa534abdf99d6a4df8b7ff1df831af8df804dd7df73846edf51b9fedf46cb22
  | 7, 67 => 0xe549cb3ae5419b8be529538ce5276e7de521b1c7e50e62f6e50d18f3e50cd6afe4e40a1fe4dfd564e4cf98cce4aea01ae4a7316be4a63fcce49dcd4ae4966ad9e4918f0ee488aa14e4809db2e46f7636e46f4b18e4629685e45de151e44e9058e4227c01e41c46fee419deb2e40862a6e402b033e4002638e3ebd116e3e26edde3c14478e3b4c430e3abe293e3aae467e399e8fbe38f2d78e36ea3a8e36043aae3247725e3245969e3154e4ee3032fa0e2f54fc9e2d452cfe2d0f16ee2b8785ae2b50a36e2a3a791e29557f5e28a04cae283c095e2785dd5e277a43ce2765726e2664f93e255616ae251264ce238d386e22ca416e22a05f2e21c76ede20cac3a
  | 7, 68 => 0xe8a2281ce898a2a4e881f5cbe8538ae5e84f3f35e847af82e8391ceae82b1c81e818e661e812d2c2e803d04be7f83d8fe7eeb740e7eb30e7e7e5d496e7e58adae7baf5ffe7b8a9d0e7aeaa16e79dfa21e779e136e773aec1e76eb6cde76a94b2e7464db5e731742de72c0a9ce72b167be70ef770e6f82d98e6f44342e6eae76be6e5daafe6e489dbe6e3ceb4e6d3c175e6c57e21e6b54ee2e6aaed47e6a3f2bee6a20245e6936f92e689e873e689499ee67c845ee66072a9e645392be6343ff9e6341ff9e62def72e62b425de62ad4fee626c786e617c15fe5f2c308e5e1b3ece5aec729e5aaa3dae5a0a356e58d562ae58b88eee583227fe56da3e9e54e6e14
  | 7, 69 => 0xec4fb081ec4ae460ec49f894ec2ec555ec2c7454ec1a7a9bec0e5b5dec0e5227ebffce6febdaeb21ebbd88acebbb6a07eba52384eb9e1ad9eb9e1840eb9a23a6eb9304d6eb8bafeeeb7e1f2aeb5feca9eb5bbcf8eb363fbceb191113eb164759eb03f5d0eb0226c4ead8cca8ead47602eacca4d1eac36ef1eab44034eaa78c21eaa74fe6ea9fda69ea8b3a97ea86f60aea6a2fdcea5edef2ea501aecea372b28ea0fb550ea074306ea02d0e8ea00f5c1e9e08265e9cc6529e9c3c2e1e9bcd5cfe9a4ea40e99c786fe985868ae9840b59e97494e8e96b5b5ee964c3aee916421be90aad35e9060583e8f2e84ee8cb3923e8c7fbc5e8bab8e2e8b701a4e8b32ee1
  | 7, 70 => 0xf02fb1eaf02d76b9f01bde68f01156c3f0100574efdecbd0efd1a4c0efc26939efae6c75efa9daf5efa703a7ef95be8def7f27d4ef78fe69ef723b61ef35bc87ef2e9b0fef2c4c96ef127c04ef04ec8eeef7c7d6eee8ad45eee2b68feed81a63eeca28f2eebd3a1bee9d8395ee8a80ffee73e73fee726f9aee5ee79bee5cbc09ee58be30ee33a10fee2ae944ee12c54dee062d9aedf34286edecc577edd69c6fedc7d79cedc3c90cedbcd107edaa0321ed91321bed8d83bded7595abed5f52ceed3f1fa7ed36436aed26731fed2597f2ed1a245fed105b43ecf958ccecf6989eecc427b6ecc06584ecb91f5fec99ef6dec8982e4ec88b23eec7226abec65e546
  | 7, 71 => 0xf386524ef37d5996f3733036f37311fdf35fc0dbf35651a9f353ee98f353e2dff33beb36f32a4c71f3201a90f307fddef303c3f4f3031826f2f55546f2d2b8d4f2d02965f2c6f385f2c6d5c1f2c5148df2b8f010f2a2bed4f27f4f9bf25261f5f22dc195f1e78402f1e406f9f1e0b911f1de31ecf1c0ad66f1bb0283f1a6f290f1a663b5f19ffd03f198f40df18de970f183f737f1582cd2f1557b6df1441228f1350785f11de759f1195156f1160c4cf1153c05f1126904f101fc6ef0e80b01f0e4d49bf0d0fe6ff0cebdb7f0be3d76f0a4ef4bf086f261f0857a5ff07b02c5f06e53cbf06840fef05e0487f0564861f04f03a7f04a4e94f047ce9cf039e487
  | 7, 72 => 0xf713d73ff6f0fbb0f6b5bc52f6a9cb55f6a17f76f68c7876f6860503f670f085f66671a5f654a10df644b462f62f3c0af61649e1f614372af60f6f16f60f61a4f6019973f5f2c928f5f16f3af5ece40cf5e05daef5dd3d9ff5db641af5d4887ff5ab2b1bf59bd365f582842ff581bfe3f56e4c46f53d76fff539d9bcf52aade9f517e2e5f4fa1d32f4f137b9f4ea1d6ff4d6409cf4b893baf4b7e81ff4b303e2f4a423e9f4a1f9dcf49f418ef476af49f46a7c83f469dc77f44f1ff8f44e98e2f43c6f52f43c38fff4329316f42ed40ef42435d0f4081177f4037259f3fd03d9f3f82decf3f6334df3d76924f3cb0b4ef3caa704f3a8a818f3a77070f396896a
  | 7, 73 => 0xfaf3b970faf397f8fadbc699fad2c617facd95fefabfa78efabea793fa95f779fa93988afa9321d7fa8a4467fa69c498fa4e962dfa4aa3e1fa44015bfa32138ffa00f519f9c6aa98f9b5e0ebf9b08f47f995223ff9554771f92dd199f92c9f55f91f3fb8f91d0056f9169e99f906a581f8eb63a8f8e30bdcf8e11619f8dbc959f8ce15f2f8b8a9a2f89ef678f88e5610f874971ff8677c43f848f742f8456696f8421c57f82e5cddf82ca004f821a1bdf818307af8037aa5f7f54a0af7f28f48f7e75b9af7dbd9a9f7c46fa3f7c208b0f7c0730ef7bb4c96f7b3ea65f7b1d95df7ac4c67f7a9cb48f79cbb55f79124fef78b4fd6f7813a1af7778d82f761f6e7
  | 7, 74 => 0xfe554becfe534461fe3de3e7fe36d7f7fe236c5afe0e2629fdeaed64fde65ee7fdd88395fda51dacfd9d02e8fd99ff10fd93ab53fd8afa16fd8a6278fd87d69ffd841247fd82fa4ffd6e436dfd6ada13fd676c26fd5b3c5afd5abb6efd536d0dfd48911bfd456c53fd08c5effcef1659fcdb532efcd4c3e5fcd1dba1fccebbc2fcb40c74fcaa14ddfc9f4a2efc8aea43fc73cc8dfc697111fc5ecc33fc510e04fc457a4bfc3af37afc3228fbfc27dba3fbfcccbffbef7d34fbc1bc8dfbbb57d0fbadfa39fb898e25fb88fb78fb77b89bfb6b568bfb50f6a5fb3e6e67fb32252bfb2e4632fb2abd33fb214336fb12ad49fb0e3fb5fb06a8d1fb00c6effaff8e96
  | 7, 75 => 0xffff0634fffea3a6fff40832ffe5fff4ffdc7f40ffdb729fffcbdc73ffc9fb9dffbc9c1dffb86463ffb3f673ffaa2795ffa45b0bff945926ff86098aff640b3dff58e3f3ff57afedff44e4d5ff3babfeff2fc474ff1f3eceff123350ff083ac1ff0402b5ff002797ff002753fef61445fef2921bfebbdd1afea4321afe9bd045fe9bb05efe971ab2fe813061fe7e7e7afe6ba077fe69f639
  | 8, 0 => 0xcf6d6570cda57470cd4669f0cd29d6b0cc838990c9500f20c5bdf350c56f7340c11c00d0c041eab0bedd9ed0bacb27f0b5d6d290b203b970b15b6280af1fed60ae213d90a6e47250a4a18090a3f15330a1781740a0dfbfc09efeca509c8d28f09ab8b680907828d088c92c208719fb80801277907f908f707f0d0240790ca2a07852a5a076d9aca076954520766c93f075d3abb06d9735906d33f7406940e5505a02dba0564122f04e60c5904be9b5d046aa9210451cc9a0426a5410402104d03cabac20396e73d0346c6ec0327c54502fbbdeb02f5fddb02c7e1c602a306a2028b04db020fff7e019bcd0d01737d880122554d011dc73700f26ece00e84b5e
  | 8, 1 => 0x194eea6e18ed5c0818b98c20186b8f5c1867ad14180f157b18097fbf1803566017c2485d17c02815179ba568178028051742223f174164871703b38d16c885cc169873f5167ebc1d161ad833161a6e1f155b0707149e7b5a147be17a14755aa7147387c8141f8fdd1418182c140ddc3213ec0a3313b478a2131d3b5412d88d1712b5374512a036a61295c32812895f39128177ed126f593f122bc8a911f546a611c9fc5911afac1a117fcfcb116093e111417857111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719109989db108bef301038dfc10fb8102d0f970d4b0f88aeee0f1c517e0ed133ec0eb2ba8a0e532e160e43a0310db3a33c
  | 8, 2 => 0x280d857f27ded55727d93e0027a4a97827928aca276f815f2639e61125e008592563fe1925029ba3250036df24f1d90e24c4815c24ba3ed624923197244dff91244d7067240356ad23d4986c23ca24ee23bebf2123a42b1a23937e852358f6eb2232fccd220a9a9b21d460ea21b4474221a9023c214b27412136416c212bd53220bd10b41feb40ca1feab86f1f96edc61f28e87e1eaec2be1e21c84f1dbf2e791da3c2791da0f8bb1d43fbd41d42c60e1d22f2e51d0c61251cc1ea541c91f0b51c7f660e1c4478291c3bd1d81c1160c61c02e4e51b9b06e31b54b30e1ad3e37a1ab4d5741a6beff41a28899f19edd2a919e4b47719b15e6819959b0d1983ef5b
  | 8, 3 => 0x3d88f5423d0bb5b13d084ce73cf2573b3cec2ddc3c05e1c63b9517d93b76d13c3b6b92a33a97ffb83a4a87f93a43de8339c95bf039559c2f392a121938d4e1af387f886f37fc88ca37c1649337a8b67b37890e22376a4f6936b623fe36aa1577368f6cac3661bf2535e8537e35895b04358261573578c84e34bca48e3471866a33e83ed833833edf33740dd1327c9e7a3265f79931dfadd331c32ec331b30d7c313507a630fa978930b17a1b30a6803d2f21b87a2f1583e82ee5f83b2ea7d59d2dbb214e2cfda1512c6e01d62c5672462c4612372b7a0cc62b5379482b384c952a5066c529e93d172990644b293de185292e66d9290f7cbd2900b4f728f2496d
  | 8, 4 => 0x5046c4424fed6a864f4e6d214f2308104ef5be6c4e26b9014def43ed4dcff4e94d2f3c8a4cfebf194c8d80f44be20cd84b8b4c2a4b43cfa04a1cb69d49e5240849dfd61949c137dd4937a4af49370ffd490e14d748be36e948bd6fe8482cc711481a343c47e5621747aec13b479295b94749554c470ecdb246f3f1d646d9577146ce968746cd9c5046bd3866465f78f84633febd45d1eda145a5e830455fb1d04541e84844ea489044d38feb449d41de4433319843cc419643cb0728438a0115436b49e542ed440f42a809fe41cd32dd41a234a6411da5b740fd5c8940f62fdf409f8ab4409e34a43ed6aa253eca17bc3e0800243da3a9703da2639c3da14124
  | 8, 5 => 0x608a602b604bbc7e6013f4555ff63ef25fecffb25f6ce3e65eec2d245ebd6c475e6214035e4e7aea5e471a635ce560465c6c86d75c5597f65c0fa18f5bcd8fcd5b919bb95b7badac5b1760205a9a33625a5fb9955a24f22f5a0f56b159bf3e13595bb8d459428c4e58871ddb58652e3d56cff38d56cdce4e56a65876567ab1f456713ef9564fc878564cc3ef563d6c9d562852a0560409b255fdc57d55b00d5b552f3dc753fc1e2653fb90b353e9ff7853e3298153d94335538ed0be533d435d532b31af5310cae852c6dafb52c0d00a52b2351452652dd552377d0751bfab7251529dc45123e0195111b38450c1bb7d50ba5f8b50a840dd509f8ca3506e3a1a
  | 8, 6 => 0x70227bd6700149d46fef2b266f9675c96f653f376ebd78496ea16f056e3ca8b56d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26bf88c416bf5ec266bf2d3266bee9c076be3cd786bd02c766bb76e036b58cb236afb3f026aeac5db6a314b076999900369904ec96952e2d969415288690b8184690b0d396874221a684ad96a67e36ec267af13ba6722ad0067108e52664a2e4d6640f86d6608c413655e0be1655be55d651a01eb64ede0156448c29f6438425e6430b85d63ff7f4763e020e463ce023663716914630363cc62ec404962a89ff7628c80ec6271ccbe621b7fc56167758561318505611f665760f5b64260bf4dc96091d258
  | 8, 7 => 0x8128f3f38124f5e780e1781880b18522804dee4d80067e947fbb0c1d7f82a65d7f1e4fa97f129df97e67abc27e2a903d7dd7bdf57dcefbd27dc3c7c37d57e2b57d4e05b97c40e7c27c3a52057c1b05047bdc910e7b9abeb87b7c8fb07b6389707b4367897af98ef17ac297f57a7938dc79fc07f67985c097795af5387937382478e4f5a27858dcaa77afb277779b444e76e1ad9c76cf8eee76b73a4776abcfae768bc9317673e45e7663a7c676518918764401fc76374ac775b7bbb075a337077596bf2d75910ad3751d0c7d749f06a773f742fa73be14ec73a4843a739f2b3973793d24735a86ea72f58c2c71e3fb2171801e447128b49770821968706ffaba
  | 8, 8 => 0x8f0252678ed4acb68e82677f8e5c135a8e349d828e3118c78e0e71cc8dbf9f568d8425078d4f66ca8d452c7b8d29a2818cb80d3c8ca877188c97eb368c53b6888c27a7848c0b847c8b3625d88b3305c98b1d15ca8ae474e18a3f96dd895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc8875e2ba881c49d687d517c587a84624877f470c86ac8c48867440dc861b4d85861a5c8185db4289859d96c685823cea853493fa85276cea8518316384fccbd184d2c17584d0ab2d842625b5841693fa84135e9584013fe783974926836cb1a6836a9b7e834aeb7f83490ab08319913682fc9636824f20f6824ebd7681a2fbbd816c4ed8813745fe8129707a
  | 8, 9 => 0x9a7f96a99a7af97c9a594c819a31aaa69a02cdee99f9d8c3999e3acc9972845b99661cd8991cda3d98e639c898c8770b98a7fe4398a6ec68989ed46797b41da897b3be8397a2ad8897941ecf9790a9e0976de83c97181da996f519d9967edfc8966e67f09668f5c0966087349629213695f9626495cb9afe95b97c5095a70165958aec45956af0e494ffe11f94ea215094dbd1b494acc952947f4d459452b81d94213f909406f9df93a06ffc93080b4c9301e1e192e1305c92bd4609928a05769244de83923c767591ffdd0791c994b7917f8e9791505196913e368f911bcb6190dec3a290c13cd39097011990943691905c70fb8faa1b9f8f9730f68f66a91b
  | 8, 10 => 0xa7420870a70cc526a6ea9da8a64e8b36a61c3eeda5ef21d7a5dd0329a5c5513da59a5c9ea5938a8ba54e664ba549f6c7a4c92733a451de4ea42a80b8a4072725a3bd12ada38fee89a304b735a2729855a26835d3a203df1fa1ea2ffda185d949a184c90da12b7e51a103dc80a0c5688aa0bdc985a08ce91fa0643912a05927dda04f7c21a039bc45a022680c9f9b20929f574e1a9e60f45a9e34edaf9deb9d439de491ff9dd97e959dd845109dc6e8679d717a869cf9c3bc9cee05e09c6b500d9c4dfd449c26fc249c0a3ca09c08a19f9bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b5cbbda9b4c7f429b237b579b0e75849b0132a19a8d182a9a80d3c4
  | 8, 11 => 0xba11faf3b9c192a0b96ac126b93140c9b8db3bf4b8b93da7b806c79fb7f0e2c8b7eab95db7ba7b55b7acf0edb72db5ffb6e02c80b6c414e4b6b375dab6270e0bb5bdd37bb57d0e0db3eb29e3b3c7f7b0b35ff266b2f74948b25ec8e9b2383e46b1f1f8aeb19e29acb158ad0fb14a7c74b13c8e04b0b06ff8b0316723b01efd54afe37ca7afd73875afabcd08af99e6ccaf8e44b8af359018ae9fb3e9ae6ff2a8ae5dd3faae08364cadb8d1c0ad7136f2ad70b361ad052152acd99b96acab5189ac911da0ac584a90aba98afbab8e1314ab858806ab75d046ab5d1858ab2b8525aa7319c3a9d79ebda906a98fa8fc3611a8f48ae1a8aceb64a837e8f9a7de7870
  | 8, 12 => 0xcb884e68cb41d630cad7f953cacb121cca965058ca94fea2ca93785dca8c625dca1e5d15c9ad816cc98e47ffc90dcec6c8f91191c8bac5fac88323f1c87c4895c82a4e78c7b80108c75b6fd1c74aa3c2c6ecb69bc6dc9e7ac66eb0c5c66c1ee5c634e73dc613a061c5af49adc54d108ec52d073fc5164b1ec4cca2acc33bcbb0c3101f35c2d474bfc242cba7c2157f87c1645d2cc1522335c11b76cfc0edcc81c09467eac08d2267c088584ac0701b3dc026c9e4c00c52d3bff74d00bfb0bb14bf942fc8bf75efa6be2c3e52bd95ab3dbd880469bd541193bd15572dbcc844cbbc64b401bc00f525bbe6ae2bbb5f66ffbb32f41dbab4727aba7a062eba53eca2
  | 8, 13 => 0xdc851221dc5b1b28dc06615adbff73e2dbe0235adb747efcdb27b5cbdae1e332dab6ff36da70651bda5e734eda1ba67fda025fd3d9f67adfd99ad6ebd992242bd982c8fbd916e5cfd90e7f38d80e38fad7fdd228d7c3a15ed7c1c93cd753c3f4d749a837d7000549d6d37c15d69e5019d6363344d5be2d13d58f793dd544585fd4c65289d4b4a79ed48d31c6d428db12d41e6794d3f99519d358ca24d304bc80d2b37aa2d277431ed2598addd20f18d0d1c37e0ed175aa0ed111535ad0c3bd27d0bc3a17d0ab1f49d09be3c2cf5bf13fcf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce63f497ce0e84ffcdef810bcd79adfbcccd458fcca5cfb7cc85cd60
  | 8, 14 => 0xed03ec8becf3ebfdece124ddeccf062fecc677f9eca0d884ec85e6b5ec58a0dbebf3dd49ebeba476ebe13684ebc5bbfbeb5881baeb500845eb1c83beeacf38b1eace13c6eaac3b0bea982129ea929339ea64a11fea3d5493e9f6ba3be95ac8b5e8f3ed30e7baf5ffe78c552be76e1fb8e7125d9fe6c3db03e6a45857e6918e0be68136c5e62388c3e604fcffe5f93c5de5d6a3fde5856fa9e558f2b9e50d18f3e45de151e4386609e337d007e286305de27e82b9e2760958e2182b15e1f09bdde1edd638e07b3ab3e010dfbadffd34dddf81d1a5df5c7d15df3cc41edeae0fc1de9c7c68de7c5035de53bb01ddce86eeddba2f26ddb2f137dd44ebefdccedae9
  | 8, 15 => 0xfaa3a2ccfa7850b9fa359d84f9dd0963f98cef47f911b28ef8efc2edf87f3071f80adb2cf7fa7a3ef7e5a0b6f7e1aeb9f7a272fef779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f5fa2ad6f5b49804f5a51193f542c7dcf4ed8e48f4da989ff4c886ecf4b6683ef46969daf42e45c1f3f2f90df3c7c4c5f3b2e47ff36e4cfcf3181916f303e5cdf303c3f4f2c3d571f26d989ff2628577f2084b3af1de1c4af1af9c79f198da04f16ea4dcf13196a3f0715766f07125e4f071128bf05ab396f04782b3efb5a3deefb3e998ef7f27d4eee8ad45eecba126eeca28f2eeb98278ee9658e8edf6a642edacebaceda65fbaeda087bded71f1d3ed6973f8ed070007
  | 8, 16 => 0xfffdfc59ffcabaaeff89d50dff652815ff33d146ff047dfbfee14d72feceb7ccfebb539efe96364ffe83ae67fe7afba7fe5a0e72fdb187fafcf71076fcd4c3e5fc327fb3fbd97b37fbcfa734fba0a51cfb8cf931fb3c38d9fabb6945
  | 9, 0 => 0xf9554771c43bc065ba47a138b91fed18a7eb8b529437159c8ff96af68f8b65ae8302b3d669904ec969742fbe4e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x284040084a18821810010943006302eca000b2028040061114304c0b2a40a1840201000000000e106eca080b20a8040043104028c0800000000000200188404063030022a861006040000000320410000d290809818000000002106ec8800b082805d920016205008000001007102f650805909402000000019020c0045448018c0c000000000000800000200620500218840046040062101038c0c0000000000030000000000007000000001c20a00000002104040000000640800000000002101
  | 1 => 0x2080102460400000000284140082014071810000000002100003088a8046040041114038c080086288849810000031408205002188220060400000000204140080a08801810010d52101303000000001c200004354c404c0c000000006082800004140820500292a4202606004250c028c0800000004088080000314c420300310a220260600000000000140084a080118100000014082050020282014604000000001840400c422a011810011920504302000000901040a00000000284000000000030828011543084302
  | 2 => 0x86004404000008521080c002c82c60981001844040e302001aa010246040010016104c0800caa1840181000d5404803020021280a106040052016404c0c0080a08011810000005901203001aa82024604000000030441800a2a9080981801183050430200218820046040065101120c0c000001a041028014d5210130300208050246040063115200c080084a1880181001014250030200232400046040000000028418008c9000718100000124082050032a8602460400000090208140084a02821810018853101303
  | 3 => 0x30860804604000010512080c006a900091810000045085203000000a00c4040065101038c08000019264101800d540440302000006a8244040043144404c0800c2292609810000000812202000346a880604000000604880c000021803101001015110930200218050246040000000018418006a80c0918100119104123020019201014604000000203880800002128610100000320062030023242804604000010502880800000002408280000000c8105001aa2002460400460c1028c08008600409181001944240e302
  | 4 => 0x102400246040036494048c0800c4a02801810000a4500e30200232208146040021484048c0800a6288809810000000006103000828608060400620c1008c0800c218209181000004100e20300000000000060030540324c0800c4a1a05181000d91001230200308808046040006814028c08008c9820518100184454c130200282a620a6040041504008c08000ca2803181000411000e302000000100c404000080a048c08000021282101000d92000230200000a4202406000000000002000000a205100000004040a203
  | 5 => 0xb20b192604000000030440000c2192011810000002812202001b20a0246040026402038c08006c82c8298100000410122020010aa42026060046416304c08000002805101000c151101302000000a80c406004050c028c08000000c09101000844500e30200000a2202406000010141080800c21920918100184424123020018205024604000010803880800000900310180114510c13020008220024604005154c404c08008081407181000000540e203003288281c6040041406048c080080804091810000000000002
  | 6 => 0x19203024604000010401880c00002908290180000028122030031882804604000000e04880c00c620201181000000080a2020031882902604000010800880800c622a011810000040012202000324a02460400650c1048c080064a2860981000064500e302001aa428246040040402028c08000ca28051810000003812202002184a804604000010d02880c00c621205181000004000a20200000840244040026500018c0800000aa091010000a0381230200288809826040063105018c080000218841010000043012202
  | 7 => 0x8201c404000001502880c008620005181000000380a203000000b1824040043006048c080086200011810000000004105000002a0044040030540314c080080a0005181000000280e202000008a18a4060002814048c0800000a8091018004102812302000008218a4060065109018c080086028091810011935480302000008081c406000180e048c0800c6212031810018c40481302000004a004404000000603880c002c82c849810018132402302000b2800146040060504008c08000022a40101001192100e302
  | 8 => 0x10820a0060109038c08000022a03101800060281230200298a02126040040406048c080086228209810000005904202002080b20a60400001040088080000202641018008143080302001aa0502460400650c9018c08000d288809810011830402302002306a9026040016416404c08008c1824098100081430023020000403024604000010c41080800409000718100000000c4100001b2400246040036454048c080084a10011810000040448203001020101c604000010c028808008c908011810005515002302
  | 9 => 0x1320100c6040042548404c0c008608280181000994000a302000000b2124040063105028c080000028091010018c4040630200302848046040000109018808008088280181001844050030200000a62024060040406028c08000020a031018011543002302003286080c604004550c204c080062a28609810010502812302000346a90060400000d402880c004002c40981000000000910100000809084060043140424c08008c902071810018c4548130200282a6212604000014843480c000020a821010000040406203
  | 10 => 0x2184080c60400000c401880c008c880071810018440412302000008480c406005254c414c08000100c07181000d920480302001020301c6040063109008c08000012a071018000203812302002000b2026040043100018c0800002188010100000410482030022a8a00460400001140088080000208801010010140006302001920502460400000c804880c008c90a091810005905012302003088a9926040041548404c0c008402c849810018840500302001b24080c6040015504008c08000122807181000004100a203
  | 11 => 0x8a0144040026402048c080064a9060981001804240630200000828144060026441038c08008610a801810000000084103000828a01c6040000016204808008090a80181000d9214023020020205024604000010540080800002028010100101510c1302001b2200046040000006038808008c8800118100000000061000029aa2212604000004804880c004298242181000d521012302001020100c6040000000008414008aa18201810018830412302002306080c60400000814008080086004031810011835441302
  | 12 => 0x31080824606004250c008c0800c4202071810008103812302000000500c4060046484048c0800c221201181001192048030200132010146040042402038c080040228071810018c4040a30200082608806040000109028808008a2906098100145510c1302000aa86004604000001632480800c090a01181000990501230200318848826040010114038c08002c804071810014851101303001b24082460400000d5410808006a9822018100141510c9302003088481c604002550c104c08008c902031810014c51109302
  | 13 => 0x10a42004604000014141080800420040718100002150123020010a8a01c6040052514304c08000000c051018010c0080a302000040a02460400001014208080040a1805181000004340e2030010a8610860400460d5200c08000101407181000d9510c130200102a0192604002040a038c0800ca2020318100188404023020018a0100c604000004912080c004080409181000852100e30200000848144060062101430c08008610209181000001200e203000322a004604000000003440000c498205181000d921002302
  | 14 => 0x30284a106040000894048c08000021280101000003101220300210a02126040045002018c080000000068830001a05006302001b20b202604005254c404c08008480c07181001894040a30200102609006040060109028c08000020a0710180000450c120200302420046040063115104c08006c82c8498100119204123020000000004210005050c210c0800861028018100019150123020023060908604000010421480c008610801181001804241230200102010146040060484038c080000208051010011920012302
  | 15 => 0x8000c4040045544304c08004c882091810000021006203000328a0046040061115204c08002c028091810019543040302000000b20a4040000016404808004a92801181000020180a3020030aa42026060036485048c0800002028690180085404843020018a010146040035441048c08008600c051810000605012302000008481c406000010d01880c008c88009181000060280e302000000b108406000010532080c006a90209181000810181230200000268904060042402018c08000001c03101800c500812302
  | 16 => 0x3008281c6040043084048c0800408140918100000058c52020000000188206000005402880c004201c09181000d910440302002120101460400001094208080000228071010018c4044130200308608146040065041048c08000028880901000590080a302000b28a0046040026540314c0800000140710180188404123020018a03024604000000021040000c620a20981001090280e302002120102460400604c5008c0800002888490100041404403020028aa22026040036484048c08002c804091810014d51101302
  | 17 => 0x20a86004604000010d32080c00c6202429810010120500302001328a00460400001140188080082804071810018142002302002120302460400614c1018c0800a0a8884981001183048030200218400046040051140424c08008c98a011810008140480302001000101c60400460c1100c080086080011810010450105302000800101c6040061501400c0800c62024018100181210123020023060882604001050c008c080042004091810010c50105302002182a804604000001612080c0020804071810014c52101302
  | 18 => 0x30286804604006150d018c08006c88209181001154304130200182a2212604006114d404c0800c622a2018100095430023020018aa42026060046441038c080000290269018004100806302003008280c6040016402018c08000020a4210180000058412020000000208206000008404880c0020a18031810010c45081302003188a9086040040544324c08002080c071810011830485302002184280460400600c9018c08004c02809181000850080e3020018a050246040030402018c08006a982401810000025406203
  | 19 => 0x292a2182604000000010441800c019205181000594000230200308a4a026040006494008c08008608209181001844040a3020018201014604001040e048c0800828040318100119104403020000020a00404000010000880800c019209181001843548130200318849026040051140324c080084814091810010543006302001b220814604004050c008c080060804091810018c454853020020a0301c6040060505410c080080804071810000000048103003028280460400001000388080040a28071810011932402302
  | 20 => 0x2028600c6040030406048c08008c98a05181001010180e3020030a8080c6040065081048c080040004091810011932406302000006401c406000004d13080c008c98203181000410080a30200300628146040060105028c080020004091810010c2001230200000809884060053140414c08008608205181000c9510c1302001920100c6040000105018808004001c091810010c1001230200034a21826040015002048c0800208140718100041008123020030062824604001000e048c0800c020a0918100145450c1302
  | 21 => 0x8a98a40400001414208080000000648818000021484202000008281c4040000081200808000010a091010000000006102000000001c20600464d5100c08008aa886498100115430853020018aa21826040046485038c0800a2a9884981000c90081230200082030246040043084400c08002ca0003181001050080a30200202422006040052544404c08004280409181000c10180a3020013280004604004150c028c08004a004091810010c21412302002020100c604004140a038c08004281c091810010500812302
  | 22 => 0x4220040400001443248080000212071010000053109202000004081c404000014032480800002020310100000504c9202000006a90040400000c90288080000202091018000031412202000002080c404000000040440c00002022010100000500c5202000006a908404000010543080800000000908100000314c120200000001902060000041008808000010a01101000005050420300000a4202404000009404880800000000908180000454022020000060824404000000043440c000021201101000000000a103
  | 23 => 0x628144040000081008808000010807101000005010520200000208804040000080048808000028860901000000010910300000a098a40400000d51008080000182429010000000105103000008a01c406000010c2008080000182051010000043402202000002a804404000000000840800002184090100000414022020000084992404000010120080800000800910100000354022020000082902404000000040040800001aa42901000000000e10200000a0a1840600000800388080000000628818000045441202
  | 24 => 0x40814404000010c1048080000202429010000000085103000008498a40400000c904880c000018240901000001040e202000004200440400000c1008808000022a6090100000324c120200000a0212404000008404880800000a8091010000000109102000008a9024040000000420408000021842901000000180a202000006280c404000010c210808000020a809010000020412202000008a99240400000c901880800001aa2090100000404c1202000004281c40400000d5204808000018a011010000042412202
  | 25 => 0xa4a0a404000014540480c00002824210100000204062020000000208204000014c404808000028284901000003241220200000808144040000041028808000018a409010000043406202000008090a406000010d43080c0000000248818000053105202000008298a404000010d21080800001920110100000454402020000082a0840600001010488080000082091010000025500202000008681440400001050488080000202649010000020441202000000010a20c0000145304808000021803101800000000a102
  | 26 => 0x202204000014d40480800002122090100000405052030000080a1240600000d501880c00002128410180000424c1202000008a90840400000c9104808000012a2090100000000c5106000002a01c40600001092048080000000268818000045485202000002aa00404000011402880c0000100011010000042505202000002000440400000c501880c00002828410180000514c9202000008a082404000010c100808000018a2090100000520c1202000002001c40400000950088080000202011010000030406202
  | 27 => 0xa4a02406000014d4248080000202629010000030441202000008400c4060000105104808000028a409010000042501202000004280c406000010132480c00002926090100000404812020000082982404000014d414808000018a07101800004348520200000a2a0240400000c504880c0000282829010000043480202000000011a206000010d1008080000202861010000043441202000000010a20000000854008080000202071010000030484202000008299240400000c502880c00001824010100000524c5202
  | 28 => 0x1002040000000314408000000042881000000010d10200000001822040000000204408000000042081000000004c103000000020a2040000145424808000020a091018000035006203000006480c406000010904880c000021a4090100000404c520300000608804040000114204808000029a809018000040441202000004281c406000008504880c0000128031018000025012203000006490240400000d404880c00000008608100000525012020000042814406000010d04880c0000202421010000045006203
  | 29 => 0xc91020000000218206000000042040c0000000208810000000040102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200400
  | 5, 0 => 0x100b02c14014130240c01002034120441003c0e024020080d0300b0280902007018040140301003
  | 5, 1 => 0x8c0000405088210201e0102007c020201e074060701b0100801815068190201805c150041605409
  | 5, 2 => 0x8170240d0b8050b41407c050b004034060200b0442b0780b0a80e0542900828004270981b09424
  | 5, 3 => 0x343305032064040c4300200d00805020020bc0903805024140140908c060241f0080903c0008c09
  | 5, 4 => 0x230ec0e08c020141e05c3a0e4060d81e02c320c0380d005084040241d0dc11008360183502434
  | 5, 5 => 0x1080d04005008050000100841024011000502400024090d80b0003f0080c02c260583e0083d02c3c
  | 5, 6 => 0x140006c340001f1244806c040483603c12038470240102c050481300846000451101910c0207c0d
  | 5, 7 => 0x141e04014010081344b0f8020104c020190d81e0c80512c0b05036010021280503005008080c00f
  | 5, 8 => 0x24050f0040400407c3806c1408c0f0602508c050505201446050381445013c0213808020310203b
  | 5, 9 => 0x200826008090441408c1605c0d15c1f03412000021581208c550080d098080445406453
  | 6, 0 => 0x1b06b1a8691a06701066024650a81f190631881507c611801e17c5e1745c0545b168091645807818
  | 6, 1 => 0x547d1f07b0a8091e87900c1f004781dc051787607c75048741cc720a871084701bc6e1b43601415
  | 6, 2 => 0x348a2248821c091683e01486008850983602c0b008832100320c82204800143e1fc0517c7e0243e
  | 6, 3 => 0x5495014020d87400c832502d24c21248910ec052407e084040142a23c601f8212388d0088c22c21
  | 6, 4 => 0x294a41508328c0b2883e08486284a00249f1f89e0009d20c050249c26c2a2689900c980549725810
  | 6, 5 => 0x2bcae0002220c362b4ac2ac0919010118032a81f2a4001903c07c362a0031d02608ca7024a607c21
  | 6, 6 => 0x2405014c12a409300bf1b4be0f0bd078152f0bb2e8b92e0022dc032d8b52d0052ccb22c4b001471
  | 6, 7 => 0x9836054a007ccb05472004a00d81f328a0324c831cc6024090a8c53108330c640240b30809078a8
  | 6, 8 => 0x35805280d50085e02436024d420c04190d30f8d21bc6d344d033c003382a19405000cd330830246d
  | 6, 9 => 0x144330a82337c2a378dd1fc3e2505207cdc2c4640f0db2e0c0368900d8da008a436400360d7040a0
  | 6, 10 => 0x780902c041d0e829ce708483248e62d40002400394a0390e32f08f20015388e1380860a8330141e
  | 6, 11 => 0xa8bb28cf501421194a83d0f3024a02bc1f3c8f13c0ef3b8ed3b002014eb370ea0800901082364e9
  | 6, 12 => 0x40c1e04102405002bcff0981e3f8040541f0241f0b00b0d8463f4fc3ec363e8f9024f83dc6d0a8f6
  | 6, 13 => 0x34653510b0cc8742802425080880100c3641c0900c0b18814418bb014b8024362c40b414dc3e104
  | 6, 14 => 0x15115060770a8314502144c012803e015120f911024b100c05440a43610f4380920c150150d43001
  | 6, 15 => 0xca027c104651845c4533005054030240921c050251628000000210141e024a40f81028005348d1
  | 6, 16 => 0x48d1f4892104c0002415480002bcf124d1f0149300cc7478da0f10e4743e4711b3c51a2811520882
  | 6, 17 => 0x4b0034ac830552a4a4120840915005078832f12807d270142116d260242a0a90a208fe4941f2ed24
  | 6, 18 => 0x1950207c3645933054ad4c805280360988302d2d4c5300a8213e4bb4bcb12d4474a0090552e0852d
  | 6, 19 => 0x54093093a0543307d39025334e0cd41913118f1084791a87e4dcc54d935009340481f024a02f0de
  | 6, 20 => 0xf01502c5f27c1f44cdd054053b85a0514020c5d2fc362153f02c092b13e4f5164f0a4010004ec02
  | 6, 21 => 0x54d551003000092f8b1280211949e0141201543014120d9420a80344c362700507c055049a148c4
  | 6, 22 => 0x53d4e0f80907c2a534a020d4c2b43152d4a2801016149488e55200451c03518bc5146f0c5380d82a
  | 6, 23 => 0x2cd1609809324210f0052540255955550021d08934d53040f102468060bd549120d8eb0555130550
  | 6, 24 => 0x1955d20ca4554935700956c0507c5805009280f12c4155695900415555580a8da024c4014a041d57
  | 6, 25 => 0x1cc3e0245e040b80f8000552d0081436d305909058d62585601d0211bcb307d5f44c040095e2c414
  | 6, 26 => 0x2188312968210d80856720c3642436000b84d1660f8121e8051e0b3300050851d20cbc175652903c
  | 6, 27 => 0x420805996d00c21194d9208050108a5b0885ac1e4cc210a8f4024a72fc8324c053943e5a81e0d969
  | 6, 28 => 0x91b4052657002c975bc00408d8054030f16e0cc030a8363b51f194b3084092b4cc5040945021
  | 6, 29 => 0x53177001760f8155d41e5d0035440b551735c86504436374052ccc00d859015170f03e0250e0f971
  | 6, 30 => 0x4557d54d7c0a8b30ccb35ec09280d8005520157a5e4461e4180101f0403153c3c414210157805471
  | 6, 31 => 0x6088728005055106040b6001f2101f0857f5017b054745987b0a88307ca02557e558520602a1f861
  | 6, 32 => 0x4c4312d81501405624026201e055871a9861f8835702620d850f1845bc12024092a004598360f983
  | 6, 33 => 0x40734185f0098c340a40a8fe4cc2a0e4150102d0a8154cd8b5a805010092800262883024210116e
  | 6, 34 => 0x5c0fe07d3a6582265409051560547a0119464c030cc7820d0e0f8713ad9264401640050858f6398d
  | 6, 35 => 0x601546795000410674a0000000d8105019c66caf4800b0c59a66487250bb0d998474bb0159702405
  | 6, 36 => 0x540f8191a6024834801544d6f651a56903e2e0093a50a3a9a3194bc23d2b07da2279a16818321d9f
  | 6, 37 => 0x242c010181901500c6469c5e280463d4541943c20c0902439014d6304051fc1f0d8bc2cc210a861
  | 6, 38 => 0x3d8d6044a06b9ad02405025ac291ab02d066a8c220ca06a4462481f6a0151ec1e0880520c3e3f4f8
  | 6, 39 => 0x301b401409470360a81e02c0b0242a07ca82e1b36c89f00406024830cdb1041b06bcf71699920c03
  | 6, 40 => 0x24033405c6f10f0f9bb00c2c0cc836e94519138054e72bc626e4836e03e6dc05191b63e0096d409
  | 6, 41 => 0x1191270c466e5c20f8050a83e07dc17000200c050a8104cc056fca0540a01b87e6f9ad0f1bd024a0
  | 6, 42 => 0x2c05728eb04409489c9720100d815150ea3ddc704452719c5025c4375662bc03118760548506009
  | 6, 43 => 0x118b847c2c0d92716c090d809474fa07c11280a0024b3631ce1185802dcd348d102d59009cc72cf8
  | 6, 44 => 0x20dd004005040f573c3c00c0b1788307c1f58d51025610d9b4014640540307c0949c03190b144c8f
  | 6, 45 => 0x6074251d1480940241524c1e1483074dd2020057450b118fd19171078e7014100010702c5d598ed
  | 6, 46 => 0x280213f8046e4642e5d63e0ae528ad4d109025d53a41f16c833fc03024a075010301221c9080152f
  | 6, 47 => 0x67ddb3f8af00dda0d81f7641f2cc2167c1504089451d8060823a81c45cc820c9c75c87024054890a
  | 6, 48 => 0x4cc3c78894378837849a4c1e077cf7458d820c36014fa4d0180a99f59880015de774a00842c055dc
  | 6, 49 => 0x845b42c2a7942c2cc2a3114d41de4150050783678c460253360c04601d72f42a0109558009054f6
  | 6, 50 => 0x4a00d8360bdeb520267a8097a522018c1024397a1e71c80916de621415570bb0f0b6009332802d
  | 6, 51 => 0x7c809664b80790020df10143628df020def008064e8a43f9337b826010db2b1ed014907b0f100d20
  | 6, 52 => 0x7d1f3378bc395240d8832cd510a80927880550fe024020843c3001555468050eb27c6a5c56620c10
  | 6, 53 => 0x2c4ed0c4610089c00d074b5fa7e4a065068374057e0d9025f717c00025f607c3630483508907d4a7
  | 6, 54 => 0x2303e1f42a7f0c41c4a44a492014be29c85014053986d48836015fb0041500038180052416e18c59
  | 6, 55 => 0xf1f1200bc324090246f0841520c782bca011815705082f19f014a0055b17f8b35e0947f4180d8fe
  | 6, 56 => 0x8040b0a91d0486d07c2a07874078a018865015b802c930f02a440dc800871c90a5edff00ca0098ac
  | 6, 57 => 0x36c3e20c1054c90208a4278050a88609a0480c0542003008090495c6b4830983c196022c41520d0a
  | 6, 58 => 0x141081d0e0cc5e39d33084020243e3f46e17021818054c495458092802d084010203e20e055c004
  | 6, 59 => 0x830e682c0908410828152e6091d815395cd454bb02c1000015344264803e8206501409018c93f908
  | 6, 60 => 0x4ac8384a110b0ed0082a20cf8002103102e281700001583c050160e360ac37940365408343c3ac22
  | 6, 61 => 0x16130a8dc0606f1b4040d80923ceb148f10f8de1b426084cf3340120c180142324c151704628009
  | 6, 62 => 0x10188692f26802395050a8100143386409016180da175e2160aa154742a1d8ca1ec0b5e21420cae
  | 6, 63 => 0x8801f2482144009010040561f23c10624150d81f16a1e0d8860242a28046874c28703c1e01f1fe1b
  | 6, 64 => 0x1625414b55bc153315c4e22402e23354f20403e0100519452224310aa223aa2102c1f000360543e
  | 6, 65 => 0x20c09859d78a912834c02a00420c6506010438f40d8188a5308a0af6e49f07c8389c2a3ea2628d34
  | 6, 66 => 0xf00915058024640561b7a22c16c180145b009592bd1d0d82142d022d4bb2b9078ac1f07d1521cbb
  | 6, 67 => 0x484bb7b41f348d158d610a9062c4031a0040a8030249c8bd0a3d1138b8648b42a220311d0184aca0
  | 6, 68 => 0x3414014a0054154706507c0520d2a00cdc20c050d8b88d23340a328c45d3e01825c03264158c0d8
  | 6, 69 => 0x3242644c2a8e1f84a89f8dc04368150f888744c80f81f7d236054927a81f0141520d2a8d40421005
  | 6, 70 => 0x7c1025c151dda8014150aa3b18046024f8269048e8098e4593e08059804398831a8052b436360dd
  | 6, 71 => 0x520f8410038fcbf7246524c2217e3e0403c0a80245c0928145500ee00e3d19529014d58f0091303e
  | 6, 72 => 0x930100909550a966500030f8850248290456014b83dc150d9b38352200c153e4a02824002c3e
  | 6, 73 => 0x6fc2a9194a60e45564649101001580060ac0d8c1050f7418b325000902432083170405194f800421
  | 6, 74 => 0x58c3919648586400142a2783e91c0b07913598830980344d1c2d88a0142a0142a45cf8514a020858
  | 6, 75 => 0x20c2a598052083e0d9040081e1c9b907c5d281ea0540592e4a5548309a4920c90014dd3fc051d036
  | 6, 76 => 0x94083900a76d8fe93df5024a0938b90cc15664a45a14014802934745ec1f054069310a0f033210c5
  | 6, 77 => 0x9994458090d82a2cd3320c104742611893172539482a944642e805000360c651310525c00355015
  | 6, 78 => 0x96836474b100a59374951d8053982120c1896257958831b4361bc6d184b1955dd2b800950be1fccd
  | 6, 79 => 0x24083d8869749307ca00147b0855c001fc20e5c20cd8025fc1fe5b868050a92d0a8a04c0833dc21
  | 6, 80 => 0x54150aa611910a078b808436530852fe1b014a09811d000150403623c05195b1004092801f97e5e
  | 6, 81 => 0xa8a39951d835f10109307970424050d81e0140b8e9536a0e700421189b80126450663988b632854
  | 6, 82 => 0x600a0025145305424c03572694e91d375b31a80520c05290213692254405040a09a2670101e999ad
  | 6, 83 => 0x3ac0407d5454c5f9c036098f40566f0141e0266e0043c548bb0866d2ee6c53d831dcb30866b9a8af
  | 6, 84 => 0x9d40207d0202e740d8362519421c360d82d1e8af1e0126fccc0e508014331fc369cdcd255569ca71
  | 6, 85 => 0xc1f05472434090a80420c830d8de9d8c007811040af00caf0a809348d10101502c615701820854
  | 6, 86 => 0x3292f280f6264040a87a0567a9e478054003600b1509001473014bd0611866678014369dc3625005
  | 6, 87 => 0x228888040b0249fa027f014159f91d0d82a20d08060050d8189f67c1d1b101009190dc054260027b
  | 6, 88 => 0x3a809290090243c3b8364a4c5a102a1883c6e283024091512000a82098310243193dce00a8107c05
  | 6, 89 => 0x52a8b01421a2a89428e70aa88009b9a1cbc0c499a18e625dad5bca4398080a81f45405a14893f913
  | 6, 90 => 0x1b83ea3d060a8154402a0561a8342620c934c009420bc09894a3a8d7468c040003e93420c1f29083
  | 6, 91 => 0x94348680207d07088044863ea48a00099f8408373408a44000480420c040400575c15a40210b41f
  | 6, 92 => 0x84bc0c436a603e29df8a5c0544ca05b913a58050553f16e952a0d2472940a8790881fa4d0b0a815
  | 6, 93 => 0x10704065048d048012a6c000429a4ccf80851d054090d8050083e0a940368bc0040411a9937831
  | 6, 94 => 0x3d4060f865260000d83c014094bdcd0169d00836a70fe0840b1c8310540942c050f8af6e48519471
  | 6, 95 => 0x67c83554831d01008454630837e01e194ad0f8093e0053fa9f21ca0280a70841f0d81f20c0b07e9e
  | 6, 96 => 0x8053e015194342cc60a889a054e94ae407fc59280833a821a84188682a3d0f8196a00840800a16
  | 6, 97 => 0x4c02a0a809a993333074740faa94e64d05f086a43d502a8d2d08c77194120cc93160095b809194ff
  | 6, 98 => 0xa883014bf048dd3002120c090111d014097a9d7aa079a9cdd3700536c15280091c53a16d4021cfd
  | 6, 99 => 0x21c83ab9a8ab4b10c80520c2116d4120d09026ac0a8ac42c09362ab016aaaa4be3610a16c0241c15
  | 6, 100 => 0x6cc93ac01e016af014954588245080278832f5204cc74025223e0a04741e65021098000a8030b1b9
  | 6, 101 => 0x54dd0241554805484822ccda834820f015281b45402a834052a46502410025ee532b220c05ac5ec
  | 6, 102 => 0x938722e464009543146a0400d0143e4764ead0955155607c153f81520c21281530fab31789a02405
  | 6, 103 => 0x1405716e31083795700fab65fab52bccd58caf4a5f80d8b30141f2f0646fc097d41e
  | 7, 0 => 0xa82a07ebcaec982800921eba0156c24cb10aa1bae6b83edd00253917c2a28005056b70241f0142a
  | 7, 1 => 0x1d0d80242a3ac2a0b4050842a1c6c5004c89000974022b1015262c3b0805b06c00b015afebeaf42a
  | 7, 2 => 0xaad1084095e2d0538b1b3c15b383eb36cc0aacbb2a1b1dec9056bf0a809016c8b1c050aac62fa8a
  | 7, 3 => 0x7edc86edbb6ad9b62d7ae936372be0842a0243cb5ad5b4a05056d4b4ca0016c0b482a3f801adec5
  | 7, 4 => 0x7cdcb9ee6016c2b96e4056e3026e20242ab86e07c6cb330dcb7edeb74870f02a026b70f09301483
  | 7, 5 => 0x8681f3d0052f80552aea1dcb10f893b8cdcb02ecb489800df6026eb026ea0a8f481401ba474ba16e
  | 7, 6 => 0x2801fae2cbbc493bc0c0b14a001436330694743cbbcb11dc93b1415b0805bb83c0a805bb41f99005
  | 7, 7 => 0x16f6025020a8227febc014ddbd4050aaf402571014090f0712f005bccda016b7026e3b1521bc82a
  | 7, 8 => 0x3ac09c001fb82ff056febf6fcbeec602578adef607efa0aaf90aae9302d9002f807ed4bded208487
  | 7, 9 => 0xc1c09be2f4870f421f06b49760a805c1401378218170445b030ab021d3012d6c1834b50a81f05421
  | 7, 10 => 0x2c6fb8170ec36c60870c260050a8740160d190096f971c2c2684405c281f060d833309c20935e003
  | 7, 11 => 0x571401402042c3c4c0501405af4c0ae1b90f01505712c46b70a81f2f2d240ab7b001f3d30cc430f
  | 7, 12 => 0xb26bf00eb70014e740d6c671824ec00150263ad2b461b02717c59394841f07c15c56cbbecb10a809
  | 7, 13 => 0x28074bd8050ab1cc6d78b16bc07c0907c051d01f0fafd07c2a3609307ed007f1ac442abd2ec0a992
  | 7, 14 => 0xc8ae9c2936054d80ab21014260143eb9b0f0ab208141f0141f3d31f0fac00571e1a800b671d0142a
  | 7, 15 => 0xb2d0202405c11d00541f17ef802723016cb00efa3dc2a0b4090ab1cb51f64eeef07a500a93901005
  | 7, 16 => 0xade116e477014090aac5c302a5b018b2893042c50170c01725056fbbc4740082a0cd6ec916e0b4a4
  | 7, 17 => 0x4dab72802a056d707c030cc05026b707c2a07c710a88302409c9f26b48bcc5c1593c9321c03002c9
  | 7, 18 => 0x3d0b1c587b0272b1932a93f12c002ac1405adc0007c0501729b841fb15be360a0ba4260a80528328
  | 7, 19 => 0x1493b1809cbee6cb80921c05b4802bfc2a3d02a07f0739c15b5d1611ac8cb72c0a81e0d8740a804
  | 7, 20 => 0x1a80bccac807c2a014150173111a165b2f90987711902360bc024050f81f01452b170f5e2f6cc2c8
  | 7, 21 => 0x39c000a81f1e41863874084930a8775da8a19abe0a8a4b341f2c4641482a0a90201405bd01f5fc05
  | 7, 22 => 0x36a4f024d899009cd82a742b73582a17f350141fcd0e1c3b3302ef8016640140200e117400b24f16
  | 7, 23 => 0x273909b11be664040a0368151aac6027380a8dd0a8053602a0a82a85810b4805cdede93ec0b7992
  | 7, 24 => 0xaeb0b283024d8050541093cbc07cdaadc3e4e4000173cb50101d33b0ab3a2609337409054da0a81f
  | 7, 25 => 0xc4ec80a86808402ae9d0016de07c2a1dc2a17e1107cdd0a883501760143e014040a939b846a024b1
  | 7, 26 => 0xaae1ae0090103c17c3e24c2a360772c71c3205f025339c89307c1fc301809abe07f18c3abb0a872
  | 7, 27 => 0x24c2a2602a2cc02c781fbe02ab3acc24c2ac4a162bef6cf8770273d24c46b173924c1f1dc050a815
  | 7, 28 => 0xd043e0aa64c98a0026baaf42a93edb02c05d032a0564f0a8040aad200ed6cfc1fcb40086c3e0242a
  | 7, 29 => 0x2f92c6cabbaec02744282b724f43016eb014b181516d0ee1990e624f00283420aaefadc1fbbeff
  | 7, 30 => 0x98109900507c15087452f02a026c20aa0a24c150ccccb44cc0a8051dce60a96e0a818bb493b2c2a
  | 7, 31 => 0xab480a874016cb1df080a893b88f4d1c05026110a805d1818d18bcae809b84332f09320f1c0ab0c
  | 7, 32 => 0xb72d3024980a805c034abf8022624f0242107ed71ed2000ca4016cd0a809024c00a933d242a1c42a
  | 7, 33 => 0xc46d2d2e1cba0030a82a0a822260033faf8c704647eb7016f6026f240a50cb337b742a07ca007c05
  | 7, 34 => 0x1a70220f0c1d0050264f5c4870a89824c982f8f4ce82a014a4b5eb9b08090a9920257128307d2c3e
  | 7, 35 => 0xab4d360b107c210241ecacb1d009328077cac05bec053d0f4084010031c5d8f7d306a02c2a0a846
  | 7, 36 => 0xb0c0b07cd8d3c05056c4014218472b07ee19c821d382a1b81507c2a000af1df13aec00b02de40809
  | 7, 37 => 0xcec058e81f5bace0f005bec101e41564b1c016c1b99710cf51b2f18d401f4081e025d0c9ab917eb8
  | 7, 38 => 0xc3805ced71bec105382a152cfd031e0a805024983ec1f9ccd82f21686ec502415d4d51cb42a28352
  | 7, 39 => 0xbb2fa016e9bc551b5015016da0270007eef0aa0acc02ad575407c1fc22110a871362d239ca093c26
  | 7, 40 => 0xb2809024bc0d8023df2007c2ac7005026bc02757b4ae22c4de027205b84605756c0f0c01498be729
  | 7, 41 => 0x1c5b9c3431bc009cfc87b7af486e4f0a8093d211b2f58b5c664842a0aaea0571d0a82a01405b48bc
  | 7, 42 => 0xb73550aae3ca093bf6b7040eb0a81524dfcc383307f590a805b001f0242a07c2a026f2c9e1b014af
  | 7, 43 => 0xc4ac3b4af9846e55c41fc5a0a0aa510024f24c93408050142a07f5bb76cb1c6bc0ab5a0a822c05ff
  | 7, 44 => 0xd16adc05c7f2cb5eb7ae57801405016fdbf01f0542a2f89308415ba07bbe4b30547bb2d2009809
  | 7, 45 => 0xc1893054941a70f24c0385805578090aa1b00405c1f4d0ab1c814bc02487016ffc0b0a64ac9b2f01
  | 7, 46 => 0xa86a24cd8be70a002f907c2133216087020781fb2ec60aaf9cec0228211c30151a82a0249301454
  | 7, 47 => 0x74098a285f8442a7f005c545e902b8016c40ab5e8361b00f5d0541f2f015d72f8015be21e3ab0810
  | 7, 48 => 0x1783e26000054932633d0a80074314c605f0275f0aac10a809b74053003c016bb01717b732db4ca0
  | 7, 49 => 0x53af9d842ab3c15b2c69adc15c4a16b3af60faee025f737098024930a8d60aadbd82f10171781729
  | 7, 50 => 0x7ee8b001807f5dd8b3c1d2c0c56d2480800f804024bc2000924c050a8052617893c21c7893adf05
  | 7, 51 => 0xb8ac3d8c2a283493fac08440919405c1120ced390a8f44e6cbb48a0078b5282ed08405b6898078bc
  | 7, 52 => 0xb28152816e28005b02eab0616b02ec48009d0c7707c983f85f4ee4f026f028098bbc2a474090a805
  | 7, 53 => 0xbf82a027641d093bc8150f8fe02477bc2d21dee60156e119164088307c2a282151942ab80a007cb1
  | 7, 54 => 0xa871aeae207c15485ff0fad2c4f6605718d182a0a8ccd940528336be42a0a81f0240524c8348415
  | 7, 55 => 0xd9c1f24c09bf6fc99320b0c1e0b2d1b5c7102c7407c8307f04b2c050a9d04ce0586c2107c1f83415
  | 7, 56 => 0xbc405cc82602421056c2bc966014bcd35d0282f905479c7b423001fc0769da0152d4d80a8154d9f6
  | 7, 57 => 0x1e42a0174300c9321c2a04015844466faf9190210630ab5c875c4cc20cbc5e30c01409d2c330a818
  | 7, 58 => 0x168ab0aca260361d0a0b46fbd0745c5acb09aba0600207978054182616ebdb0c04009c6404af21b
  | 7, 59 => 0x1c64f0c4044e722d180b47d4a026bb017143d2c60a8260007453aee502b7adc04d35713007226320
  | 7, 60 => 0xb38094082a008003f8982cf343870f5c6de816b707ef10ced2358031a8020a8c0015eac5f6ab4d51
  | 7, 61 => 0x242ad66ee01405d2cf42bc10db2ef0273807af800ed2c2c05d30740a95102759027111cade07f6b
  | 7, 62 => 0x1941f4870b0000907ec05e13b07c1f1187407c9307c93c20b3026fb07c87d0805d00102802a024f7
  | 7, 63 => 0x7b295bb26c0c059c90239b6d5e350bb2110f02a361d0d3c00ae083014a03682a2cc052800407c74
  | 7, 64 => 0x7ee102ca0bed6e0549808815b32bc0141f2cd71afabb0b2fb07ed20a82a056bc0270100c0528064
  | 7, 65 => 0x242ab330600c2ab00fb0245e1c70d0561604af8040369415107c1506005485020a809bd978014c8
  | 7, 66 => 0x7f6e20f08016c5b03428443c8449339ed501409b48d81c45eb2c09c38090a801d781f0f81f016ce
  | 7, 67 => 0xd5c15026e9b5c2c1a4d80a80907ec50a83e376c0bec091781e0a805040464eedb1aacb0a9d0cc2c5
  | 7, 68 => 0xf05f19aeb2c480bb0150998eb5c05b142abd9bebaf3d81487b003c0aac9056c0b2f05b4ae90176f
  | 7, 69 => 0x4857fb8809012f80a81f0ab250b41e2009301421332fdd9477cbc040f02107c0b21ec0bb61102736
  | 7, 70 => 0xda41f5c72d026d37dc030aaf9054a04da154568a2001f0a802b0071040f8cd01f0aac00aafa2f003
  | 7, 71 => 0xb3418dc5512831fadc3ecf02a00f0024efe3acb1bd8090a9620aad2bcb340ab4838770016d23030a
  | 7, 72 => 0x2f2c5c0e1c01765b10090f810b5c05dcb38d3ebd0275f990210a846026b9026050a8330142aadc1e
  | 7, 73 => 0x1d317b0b41adca45c42a0a82a060090a978026c2b9815b4b7359acb5e0055e015002f9c1cb12f24f
  | 7, 74 => 0xcca00240584403c3769014050f809b0a153d108beca0024a024c2a02f4d260362f2cb07ef8c72b7
  | 7, 75 => 0x40b1c856c0814a0817290242ab035509acb32003b0805026bc21c2ac4e4faf939262bb00ed7c981f
  | 7, 76 => 0xd97413e0001dc2a372c0af6ce042b7b302ab4ec007cb11d37407ed92f82d0a898d001fc6319c446a
  | 7, 77 => 0xb6c5fb0b30b8ec0be0cab501fcdef41de1a8eb15b5ec00a803b5b4293805008a4dd6c907c1f0142a
  | 7, 78 => 0xbaeef0a877ba2150542a423690a8d80ab76b024f1eecdb0d3b078a0b082a010b55b8050a8b5c78b5
  | 7, 79 => 0x332fe59893b4ac2014151de1581466bb5787716e0aac05bafa07cb1de0d624eb9bb377014dcb52d2
  | 7, 80 => 0xab792c415aeacb014980a8640a818cd809b8421af0cc2f005b28935e02a056f9caca0014212502a
  | 7, 81 => 0xc4b38016d79f8090141f07f7a7fec45c4c00164ec9e8ac10050276f0aaded0471ca01f1c6ba0a802
  | 7, 82 => 0x84b1b142a07aff0782ab024f3dc0524c05302dabb978ca02cc02fab2ef6bf805b4833c2ec00aa1b
  | 7, 83 => 0xc82c302c870491621c7b0a81fcb108c1ec4016de01405086eb872050a87b026f1c48090d826dec15
  | 7, 84 => 0x280a01d2c5becf417ae00081507f24026d505409bdabc07c09d0d21d64051d2c5b48155c409ae82c
  | 7, 85 => 0x26c0c4a05b54770a815b171385446330f40240501732026d51480501498b4422be74fb942adf316
  | 7, 86 => 0x16d6df718ca4a0adc05015022817f14a8ac0005c982a0a8090aad2b14c008821d182a291f6486f6
  | 7, 87 => 0x7f7e07eb7ba708bd82a93d08adec00a82a02c09000c040805649710f8beba80407c050043e0a8a0
  | 7, 88 => 0x84092801fceef9c1afb26015c782aadc1f07c210aae60ab1502551b000102744bd01f07c930a893
  | 7, 89 => 0xc4cd81d1217437f63ad407c2a24eef024bcc703c3aef807c22cc33c33087040093602aadc3cc0ed7
  | 7, 90 => 0x1421e0436aeae9014050f09302758af009e00212fb50992fb3ac2a07e110a82ad56fa041390a874
  | 7, 91 => 0xb6c1f0264f2c418bd89864898b6466054eb006b7408c01d2ca0aaee054e7c9cb1adc09adc2ac341f
  | 7, 92 => 0xb14152cf1f482e1ca42ab143c2f01f5e32a07ec326327152cd99022b48779417f07c21026f60ab36
  | 7, 93 => 0x2f07bb48740ab82c4ac8026c9afef7088fe016cbbb42a0a8e1b18220572808493be8057d846df415
  | 7, 94 => 0xa82ab641207aff0a82ad0805016c502d1624c2a014152c72cb02fb026cb024cc016d00f09305401
  | 7, 95 => 0xaae9be41f0a82a062bf0241fb9ce1016f40a96eadc2a02401b7acb0a82a01672cf4930043e0242a
  | 7, 96 => 0x780526337cb405bc78386c101c42a0aab7990332801e0f08314b100ab0100cb17daba362fe05493
  | 7, 97 => 0xb4c1f4e40521f8407c2ac0c15b503e0f0090a80536ab73203cc982add4260d933bd9f7cdab72f009
  | 7, 98 => 0xadf850842a0542a07c002634200b65b64050a8f407c1f260051edb407ed20143ece81fb1720af01f
  | 7, 99 => 0xc4a0cc13907c46b48770aade2f133becda07ecfe1ac0d930507f0d24cfe07c09cef6328087ce01f
  | 7, 100 => 0xb16de054000a877c3c2105409d96c6aeb1c56c2a0a81507c3ec5046bd0a002769398a0016e13dc98
  | 7, 101 => 0xa86a0cc6ad66b732093e1c778572a016c9c986600c0902f55e1cb10cc05d3ebaae4bc1781528098
  | 7, 102 => 0xfacd0241574151b098e24f41b6009013320aab71dc1fbef69c1732ae01f5c42abfc21d00b102c2a
  | 7, 103 => 0xbe02ab6c2a3d00504312290a0ce02a3c41f17ebd17f3b4c4b3b4b7a3ec0b0142a8eade056e6292c7
  | 7, 104 => 0xf8090146e280090a8743d341292d22624fceee8cc06a07c1f06010c20740161101616d08e73c4a0
  | 7, 105 => 0xb8409027127432a93c5faf02abd02a196c50a81f3332d1deba11ab707aed098090141540939d5e4f
  | 7, 106 => 0x56e2b103e02711c20986e403b84af6e40907c032c6fac302a024b140b88290bcbd02a0542a0aa1b
  | 7, 107 => 0x260a04eefe0a82ab02ea362642621107ee1de0b10a82a07e15b0005300652cc9802c770882a5b002
  | 7, 108 => 0x1b8d8d0893b34013617fbcb09b16ee0549301493b402a0142a07c1fbb83eafed60241f0aacb0241f
  | 7, 109 => 0x3deee014f8260100a94e00005cac151531324c2aae409c1f2a260090f8985c6ba024b31ec7b0601f
  | 7, 110 => 0x7f370aaf0000040a80901405af6d7858030ab0ec3ae50a846b40b107d51d5af907c2ab80091d0b3
  | 7, 111 => 0xbdb8add354845ffafc3cb4815084050a815d374f0aac207d2114ade07ca0056c107cbc1dcb307f89
  | 7, 112 => 0xca6f6014041d02a59af4bbc037402a0170cbb81f2833c262bd24c1e5c64fce82a02eb80243c01726
  | 7, 113 => 0x39f032d7370141f0a82a546c04cc150542a2f2c0c1b2a1a883014fb28009d08040255120f2781405
  | 7, 114 => 0xbef3a0245fb502ae1749bf005ae805990800241f2d711b782acc0834cc9328010c5708016110a805
  | 7, 115 => 0x992cb58a150242aae96e19acbe2ede5d8b12c498c342193f02260090f8094cc1fbeac0d5f292fb1c
  | 7, 116 => 0xcdf3b014098eae51c6e86e6e6b2eda0fade00d20015a7362b9026720aac3024030a9220178107ecc
  | 7, 117 => 0xbd009000d6014a0d571fcb5d00a82ac483e0637e5e2050f2d002578b5f870240907ef80aac9aff04
  | 7, 118 => 0xe341f0aab7d080347493c5f8c0a805016f9016de0148307c930401f260930ced924f3a0142a07809
  | 7, 119 => 0xb6415c582a2802a5b82a0cc2a0a86406005de4bc0aaf4d0c6a042f97db0c85804ba46a0aa4f21d7b
  | 7, 120 => 0x142ad185f3d02a0166486c3384405b3405152640a80502472b80045b898062d1bc4a0af4bc0142a
  | 7, 121 => 0x481710ab010a87186c6526005e38a024ec50a805bd0091c4930148786c3c0172921c03c18930f81f
  | 7, 122 => 0x2d403c32efbd2e8d00092bc6a6e7155471c0ab05b0102016dd4561bb7215014af055b9b002a3f805
  | 7, 123 => 0xe160172002468b6ede21c032bdb90ced2d53140a82a28015b5eb90161b0174b07f3c0240501421
  | 7, 124 => 0x262d21dc932f3055b82a026c0740831d05f0a921014981ab0f0248720c330a86eb18831a49304005
  | 7, 125 => 0xbd2c415021bb41f00c152c60500c050a8051baf43ecd8bf2f985454d400539805b4815010bc024a0
  | 7, 126 => 0x152c1742de00ef4941d0844981c405aeaf93ad8e0cc2aaddd0d48a0cd00517ef60f81f014bccdb08
  | 7, 127 => 0x14930a83307aea07ebab009301409b103328005e12c55b0ccce093b5c090602a0a82a0f8650ab04
  | 7, 128 => 0x40053002abec090542a000bc0154eb3c651aafed5c000240501400024059f81f0aa16adf8fcec79
  | 7, 129 => 0x16d20102a0a8c807f90b48a00982acf421d0ec0ae8932c6da07f2c4e4050a82a4e42a0781f21f72
  | 7, 130 => 0xab921df91bab491ab1fb6809088da86818c3ad207ed121c090542a28316b882a07dd0016d70545f
  | 7, 131 => 0xb5acb7df940602abc86ee4c981caf024c1eb482a47d16d26c0b48740aac00a82a0081f08409bd346
  | 7, 132 => 0xa82a0542a7ff7c280a002522adf4917c010a81f5e005d4178489712601f0aab90a82114864aeeb7
  | 7, 133 => 0xbdb65bf6fc5e2f9014090a8a0bbcb3cd6dd017850241fca82a21edc4882a2002a547180a971d0c04
  | 7, 134 => 0x5746014980170606036d34218152293c04e540509b011a809adcb55e0150015100b4b0aace0541f
  | 7, 135 => 0xbf328024102833badf2ad4369c2898282c0190cc1a6ef0541802409014091d2ee05405c782a07ca0
  | 7, 136 => 0x3756ed56e00aaf639b8f026cf0242a24eec00c1f0881f870055bade7ddeb056d2adc020141f17dbe
  | 7, 137 => 0x93d5137003b081fb2b2924c98c5340b2f4b01539014051aaf914a50302150572b084741d01fce01f
  | 7, 138 => 0xc44052f05f24df7b6ae3024058eb611cb42000710aac524cd624f3705741017170aac5b0472048dc
  | 7, 139 => 0xba2e102702814210a8153f80993f961d0980842a1c880b033ac2c2a01405bb82a5c5d1c2018c2072
  | 7, 140 => 0x7c314eccc024870260507c1807c050a81e01493b5ecb3c4feb7b375bac55d81f024f40d927cf4bc
  | 7, 141 => 0x20d78a3f1bce0b11c6c0024095bb02cec2a40893361393633ab582a118fe07c05016e90a82a0a82a
  | 7, 142 => 0xbaeb7af3970249320c03026fd0cc2a026c2bec2a056c4adce6c4409834330ab04025f706052b02fa
  | 7, 143 => 0xaac24d927054a4b5f01d9498b008307c2a0a81fc7c090facd0564f1c43e026fa3982a0132d02f73
  | 7, 144 => 0x7eb786c1f48815026dd262b7260b5c3c2ab72c2af47b0241f00087d802a0ab0a0241524cd8e60e6
  | 7, 145 => 0xbd81f21c930241f0263a1d2e5118e12f36928316b5f3b040055bb3c0aae006009014210a82a0243e
  | 7, 146 => 0xaf4718542a00e40118092803ec5ec5d54f4088053d2f4b0015486d284415149780a8981a72726077
  | 7, 147 => 0x1940940acb00502086ddb4898baef6b0341026dcdb6152cc5228093ca74007c0b086f5c1c6ab497f
  | 7, 148 => 0x26c0056de0f8a00a893ceed7ae4cc0a9f1b045fba005cd0e10f3152c7971d02102efcb543ed0ad2
  | 7, 149 => 0x24f8c0a877016111a81f1ab574581f0142ab082aba0981a415ce01585810054bc014870cc1fc0eba
  | 7, 150 => 0x56bd2812124f0d0ab0b5b822024103e2050a809360050f0c0004d80aafbaf4360a916e5ac5c80d8
  | 7, 151 => 0x33009c00b193c15
  | 8, 0 => 0xb3799026d2d7eee24c2a24f0ee671024c09e681fe171007c1fe64a024f855e32007ecd0141fb9320
  | 8, 1 => 0xe775fe7005bd01fbe39a28320e5f9ccec1fbd39b28310e5ed224f85bd0a024eb8b481fbb893026bd
  | 8, 2 => 0x24fa1ae005bb8980aaeeae02a07f9f282e1e6c1fe839e2639ae5c2ae7f9e26320ae01fc401fb342a
  | 8, 3 => 0xaacdb34930142aceeb80170ed7c93e6409e839cc3ae424f99e68a0b140524fa124ecd2839b24ecd
  | 8, 4 => 0xc8005e831ce840507c9307c2a0aaee0179e010a0adca00ab20026cde7f9e02405ae39b017a00a805
  | 8, 5 => 0xe8ca007f9daf4050aabd0a82ae8ab807ebdcef9707c1fe86b807ca0e6c93016eeb370eae320e641f
  | 8, 6 => 0x24c2a07c1fe779dd7c09014a024e4f0ab5fae2ee0279fb3799d7ecd0242a0aab8e833b0179ad7ca0
  | 8, 7 => 0xe9009ae33bae02a24ecbe682a0ab9a014050a8a00ab5f0aac0e86ee0ab97c38090ab0ee5c93bbb20
  | 8, 8 => 0xe7f20b340907c05c839a0ab3be80090aac2e742a0a8050241fd7eb70a8090ab97e6ecd056eeb3415
  | 8, 9 => 0x2493ceee693f3b07e4f07ecde74930a80507fa1e742a0a8930aacde841f0a81f07c2abb898016cd
  | 8, 10 => 0x282cb86c2a0140524c09017a4d7c93b9ba107c980141fe7493e900524ef407c2a24f20b9a4fe6a1b
  | 8, 11 => 0xd7ecdb9399016b7017a4e8093adf5fe779c0a82a016e6e740907c930242a24f3b24f9b057a3026b8
  | 8, 12 => 0x24c09282b8bb89828005c809824c93e6c9326093b0310b0ac0ae385bbaeee92c201720adec207ec2
  | 8, 13 => 0xe939e24fa00161bc409386ec524ee6b341f07c1fe73200a893b879f5e39ce8093e6ca0e740524c09
  | 8, 14 => 0xe901fe7409c3ba3e72eeb4b5fe66cb0aba4be2e6e87a0e8ecbe8f97e7893b2c05b9aeeb3405e7e1b
  | 8, 15 => 0xb0399b48a024f1002409e93850242ab141f24f20e6c15b92eeb982ab92b8e7c05e7ae124c9302409
  | 8, 16 => 0xd7c09e5ee6c4320adc93b9acde1493b92b8026cbe7eb8b0005c82f4e82ee0ab5fb92c0c382a07c2a
  | 8, 17 => 0xc42b8e6fa20179ce16b80aaeee902a0279fae320e7aeeb90a00240907eee2631cc43a4bb893e7385
  | 8, 18 => 0x24f9f0ab9eb9009e802a026f80170ec3af8e7f99bbb9e24c2a24c2ae7493e7004026cd0ab9bbb809
  | 8, 19 => 0xe86e124fa001415e6c2a0ab0e026e1c4397e6785ae2e10aacd0179c24eee07ecd0a805c8397be3a0
  | 8, 20 => 0xadeb807fa0af42aaf6cd07ec524f9d0a82ab142a0aac501415bbb9bc3b9f0175fe679e282c5e6809
  | 8, 21 => 0xc701524eb8c7320adecd28005e6b9fe782aadfa4e8409adf9d0270e01799b342abbae6e7397cec2a
  | 8, 22 => 0x28093c80050aab80173be8b10d7c2ae6c2a24fa2d7c2ac3815e88050ab9928093e86b8c72cd01498
  | 8, 23 => 0xb34150173bae01fe5c2a07c05d7eee0a809e6b9d016cdc43a1bbb85026eee5c05c801fc8320b92e4
  | 8, 24 => 0xaacd0272001405ae39724f9f0ab3bb379e2802a07f9a027a4e72ee24f9a07f9c0141f017970aae6
  | 8, 25 => 0xb9ba1c8320cec93e5c93e92e4026cd07c05e76cdc83a0e764fc3ae6e679b02409e6805e871c07c2a
  | 8, 26 => 0x1578017a1ae02acec2ab379de6c05e6809c802abbb3be88a0e681fb03a424c09017a1c42c001785
  | 8, 27 => 0x140507f200a82a016e4c82c20179fc4005e7b3bc80a0e14a007c05adf20e797807ec5b92f8e701f
  | 8, 28 => 0x279e024a0e5f10ceeb7016eecec93e9009e72ee0170e07f99e141fb9b1007c930aba1e1498bb805
  | 8, 29 => 0xc3acbae2c0bd3a0e64a024c1f24c1f0ab9fb039e24c93e68930aad2b02cd0a8050ab9a86f9ce7c93
  | 8, 30 => 0x24d7807c05263100a978c3ae6e17990aae60a82a024a0c802a0ab9b07c93b92cdae093ae3a324c93
  | 8, 31 => 0xb039cae005e6fa10271024c1593e4fae02a282cd24ec5c82c5bb805b17a4e8178c8009016c5e902a
  | 8, 32 => 0x2ab93a0e5c93e7eb8e90a00279ecec2a014a007f9e07c1f24ee607c93
  | 9, 0 => 0x93280a0280a028093280a0280a0280a0280a0280a02809324c93
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 7 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 8 => checkCutEntry dom_46 roots_46 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 136 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1355 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 1344 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1355 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split z6_1136 (range_split z6_1152 z6_1168)))) (range_split (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 (range_split z6_1232 z6_1248))) (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344)))))))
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
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1483 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1472 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1483 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split z7_1440 (range_split z7_1456 z7_1472)))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 348 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17361588767113314355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128570__k11_aux

theorem PEqualNP.Outside.V_meta_128570__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588767113314355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588767113314355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128570__k11_aux.upper, PEqualNP.Outside.V_meta_128570__k11_aux.lower⟩
