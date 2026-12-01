import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102894__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0c0c0000000000000ffffffffc0c0c0c0c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaa00aa00ff00000000000000ffffffffaa00aa00ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c0c0c0e0e0000000000000ffffffffc0c0c0c0e0e0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffaa00aa00ffa0000000000000ffffffffaa00aa00ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffc0c0c0c0ffc0000000000000ffffffffc0c0c0c0ffc0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffeac0eac0ffe0000000000000ffffffffeac0eac0ffe0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [90375074498144, 90255285182534]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd97a84a0
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280028002800280028002800280028440044004400440044004400440044aa00aa0000000000aa00aa0000000154000001540000015400000154000200020002000200020002000200020550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(9, 73), (24, 56), (25, 57), (25, 89), (32, 96), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (64, 96), (65, 73), (65, 97), (72, 73), (72, 104), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120)]
def r1sG : List Nat := [9, 24, 25, 25, 32, 33, 40, 40, 41, 41, 48, 48, 49, 49, 64, 65, 65, 72, 72, 80, 81, 81, 88, 88]
def r2sG : List Nat := [73, 56, 57, 89, 96, 97, 56, 104, 57, 105, 56, 112, 57, 113, 96, 73, 97, 73, 104, 112, 89, 113, 89, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [89236959737952, 53984807706680, 89168641810505]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 53), (52, 54), (52, 116), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [6, 7, 21, 22, 22, 23, 23, 32, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [70, 71, 53, 54, 86, 55, 87, 96, 97, 98, 99, 100, 53, 101, 54, 102, 55, 103, 112, 53, 113, 54, 114, 55, 115, 53, 54, 116, 96, 97, 70, 98, 71, 99, 70, 100, 71, 101, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [91478897804896, 93558148587590, 91427827966022, 93678928814133, 57274818446902, 90323552777568, 73835174311264]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 5
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcb1696b9bc3a6d2a760f1d985be974e83a6ad513
  | 6, 0 => 0xff3818ebfee325e5eda32f29d3ddc970cf173baa7acb145464980b29623d3b8f6018f227563813934c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0ee000000ee000000ee000000ee0000cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000f0000000f0000000f0000000f00000c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00000000000000ff0000000000000000ff000000ff000000ff000000ffff00ff00ff00ff00ff000000ff0000330033003300330033003300330033ff000000ff000000ff000000ff0000e000e000e000e000e000e000e000e0ff00ff0000000000ff000000000000f000f000f000f000f0000000f00000
  | 0, 2 => 0xff00ff00ff00ff00aa00aa00aa00aa0f000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffee00ee00ee00ee00ee00ee00ee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x45a8a0549ca10291050814873140a4188205
  | 6, 0, 0 => 0x8b39680622ca19819672864068916728588b3c0a0623ce5081887285c0622ce2081887194206234e508188b385806
  | 7, 0, 0 => 0x8b394206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03c0e03f87fcf8001f8007c0f03c1e3c67b00000fffff80f0000e00007c00000003c07bccb3219b3566fffff0000000
  | 0, 1 => 0xffc0000003ff003ff83fffffffc007cf0fc3e1c3984ffc00ffc007cc0300003f07f00000ffc0000f03c0e00007c
  | 0, 2 => 0xfffff19b35660fc3f1fc0780fffff000007f00000fffffffcfb3e1fbf77f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53d4eabf87fdf8007f9507c5f17c5e3c67baaeabfffffacf5000ea9507c551544a3c07bccb3239b3566fffff956afd3
  | 0, 1 => 0xaac00ffd502c003ff002af83ffffffffffffa0e83a1c3984ffc00ffd507cd53546abf07faaeabfffffacf53d4eabf87f
  | 0, 2 => 0xfffffbdfbff70ac2b1540780551540000053000006a9502cdfb7e7fbf77f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x20ca0b61
  | 6, 0 => 0xe1bfe3c066c2c4d160f6a664467828751b195de4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 73), (13, 77), (21, 53), (24, 56), (25, 57), (25, 89), (28, 60), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (52, 53), (52, 60), (52, 116), (64, 96), (65, 73), (65, 97), (68, 100), (69, 77), (69, 101), (72, 73), (72, 104), (76, 77), (76, 108), (80, 112), (81, 89), (81, 113), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124)]
def r1sG : List Nat := [9, 13, 21, 24, 25, 25, 28, 29, 29, 32, 33, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 65, 68, 69, 69, 72, 72, 76, 76, 80, 81, 81, 84, 85, 85, 88, 88, 92, 92]
def r2sG : List Nat := [73, 77, 53, 56, 57, 89, 60, 61, 93, 96, 97, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 53, 57, 113, 53, 60, 116, 96, 73, 97, 100, 77, 101, 73, 104, 77, 108, 112, 89, 113, 116, 93, 117, 89, 120, 93, 124]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [93583918522441, 89237027108192, 54002053368120, 57300707008565, 54272637624376, 76060068231264]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe31d316475c649696b6599a859e59e8a
  | 6, 0 => 0xd61221bdce189fc0ab927ca78b6345506423bffa63ae42645ee3a7ef328aca9e1cc4b5b9
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888088808880888088808880888088833330000333300003333000033330000888888888888888880808080808080833333333000000003333333300000000ccc00000ccc00000ccc00000ccc0000330033003300330033003300330033008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cf3330000000000003333000000000000cccccccccccccccccccc0000cccc00033333333333333333030303030303030444444444444444444444444444444473303330333033303330333033303330cccccccc00000000cccc0000000000030303030303030303030303030303030
  | 0, 2 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc0000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x489010290c23814861140a4188205
  | 6, 0, 0 => 0x8240640630901881a043090162190178188e1202062344808188613020621848581886508206
  | 7, 0, 0 => 0x86120206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc03000ccc6dfff003fc001fc0d83600c0c61800003ffffe00fe000e00007f3c0f0003fc1fb0d8361cccd6dfffffc0000000
  | 0, 1 => 0xfc3fff00f81000003fc00000fffffff0007f3fffff83c39c6f27c9e3332923f8fe383ff9ff00000ff00000338ce383c39c6
  | 0, 2 => 0xffc03ffe03fffff000007fc00003fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c9722cccc6dfff003fd551fc5d97634c8d69eadab7ffffedcfe800ed5547f3d2f4927fc1fb5d9763cccd6dfffffe4aaaf23
  | 0, 1 => 0xb42db600f812ad003fd550dcffffffffffffffffffdbebfe7a2689c3332923fafebb7ff9ffab6adfffffb7338ce393c39c6
  | 0, 2 => 0xffc02aae03549520000048c00001b5550dc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe15f7ebec3e03a5073bf584e3d85d3a813568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 48, 56)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 73), (11, 75), (13, 77), (14, 78), (15, 79), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 54), (52, 60), (52, 116), (64, 96), (65, 73), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 100), (69, 71), (69, 77), (69, 101), (72, 73), (72, 104), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (76, 108), (80, 112), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [6, 7, 9, 11, 13, 14, 15, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 52, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 72, 72, 74, 74, 74, 76, 76, 76, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 88, 88, 90, 90, 90, 92, 92, 92]
def r2sG : List Nat := [70, 71, 73, 75, 77, 78, 79, 53, 54, 86, 55, 87, 56, 57, 89, 58, 59, 91, 60, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 53, 54, 60, 116, 96, 73, 97, 70, 98, 71, 75, 99, 70, 100, 71, 77, 101, 73, 104, 75, 78, 106, 77, 78, 108, 112, 89, 113, 86, 114, 87, 91, 115, 86, 116, 87, 93, 117, 89, 120, 91, 94, 122, 93, 94, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [91376288555081, 57309178185270, 99313404688473, 101289089720398, 81561954891104, 93678928814133, 57395162727989, 57571172507704, 56209751554102, 99090066399307, 91462187704390, 76060101588576, 93592508325959, 55363527330104, 91461853263968, 89168675496521, 57541191622709, 99176488202296, 101512427944009]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 232
  | 7 => 1148
  | 8 => 722
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbd69c75f3ed267bdb8447d4ba247e60b6d7013090f8dded5ef192834f64656048f4a0c5236373c8
  | 6, 0 => 0x3f066e723d98843d3bcc8cb03ba120e53abc38c13a88e505390bef9f38e6555b3840ca31378efcc43701c371346dd330344834d13428c1dc32bde88b3248d7c430fe51bb30cfacef2f210d512f1fd6162e4e66502e17f6b22e09235b2d44d13a2c0753bf2bb96e0f2b82892d298c00e429175728265a8c1326068d2a24b15c2122b767d621b6fd7920e41a8a1e8213c41d2df3651d2bfa761bfc21811b0a11d51a8f12ad194f9470194b31d71748216e15cbd608140c302613e0f38b1242e96b1230600a11cc76e7108f96820e5d17100d34df2b0c679d3c0c269c1b0b3b4dc80a5c76a9093d2d1b090a57b5077d964b068b4ae90669ae6c04a3defa038596bd
  | 6, 1 => 0x8cdb9e198bfcbcea8b72df2389a2c32f88325f6d879ce6da85dd500a8505f00984953be7823b4d35820c244a80e20c3c80b60c867f109c2e7ef481c27db24e797bce137d7b8a8b207b28bf32799d7605777d139476127a4c75f2c74e72acc4587299b261714314ed70da1b917092cda17009635a6fe43def6996482e69810b7666517f8d64b8cef46327b6a762c38da1624384bf61186c5e60d319805e0cd01e5ce98c905cd417475b2b1c3f5b148077594311d458f4e7e65735511656b8a78b54c8461e540ceedd52a2205b524d580d51df8d424f8c197e4f29f5844a219f00487a9b77466de46c466a589444ae4d9c437649ba41f42d0740f30c713f1e783b
  | 6, 2 => 0xcc8a90bccb287e1ccad1c59dc932be79c92d743bc91bc803c7199b1dc47105bdc423a598c3972532c30e075bc2f54f1ac09e0f93c091d65cbccdece7bcb0a2e2bc59ec3abba9dd53ba7695eeba39aad7b9acf019b8b410b5b74d6611b5ce9124b5c100a8b2d78d7ab117e798afeeac91af5e0b7aae0ad2e2ad967dc7ab61ad23aacc3b42aaa0af77a85933e1a75309b2a73a4770a6228482a5e44239a50cda45a4376412a37b73b9a20512d8a1c2bc62a1aa04219f7bcd7d9f3c932c9c29c6a99b8856e09a5ad7019a088c2c984537c8946608679412d7869412361793b108bf92d9416e9121f11d90a5c2ba907d455d8f7e0f5e8f05fa038e552de18cf978fa
  | 6, 3 => 0xffa6675cfed3f6a6fe7c9f6efd128a25fabe6e53faad1b2ff9c50cf5f5d78a13f4d03a1bf0f3e319ef39d550ef211d0fed1f63e2ec882085ebd68823e76c42d5e4cd1be0e2e29ecbe28ad782df93a716df4548b4de94acd2ddee8390ddc66d11dd52442bdc54015cdbb477b5dba2d69cd9743a36d96f6801d96a3a95d69461ced670c85ed2ebf68fd2224329d12d4ba0d0ad11cccf261768cd21a509ccf9c216
  | 7, 0 => 0x11e2ae7f11a959e01112ecc410ffcc9c10de347210d0e74110c2f5050fee7d350fe7cddb0f58defb0e996b160e66d0120e42d1090e3a65150e150fb00dfabeab0d4662230d3e6d8d0d2f729f0d16ba5e0cf585ee0cb169890c1b80000bf9b96f0bda75390bd6e25b0bc14fd20b54e87e0b37ca880a6e173a0a35e04f0a1f6bcb09a31386099ff0cc099bbbfc094af262093d2d1b08ff05a508c5f60d08a52ce10848feaa07b3f6a5077d964b076ca8b50703f3cf06ebd09106e6a5af069311150653180c05092f7504d04f7504c274a20422f81c03ec7ec8031df9da03037fac02b5072001d9bbc601b4c16901ad74d3019b0ddb01701e9d00bd3370008f734a
  | 7, 1 => 0x2081c225205b4efb2027bcc8200418631fe02fab1fc571071f83d1e61f31cd9d1ec9a6f71ebf41ed1ebb6f221ea2837a1e99ebb21e706c7e1e5de5d51dfae3f81df8bd821d8159301d4bb7dd1caf01861cadccc41c8e841f1c71e4881c5e9a9f1c463f541c1b4f211bf5e1041acc24da1aa030a61a9197481a3cd7d119d243d01975eccc19352012191a04c918cbaa3a187b8296187aa23a185335d21815c0da17c4581e179f56e017730fed175808f01749637516aee9a8166030cc16550e6415e1007b157a29341565edc315487ca115104eee14e9bf22142c76a413ead60413db80c413cca60e13b0aa69137d159a1283b6f3127d7552120d0f3e11eb65c0
  | 7, 2 => 0x2dcd83092d65b05f2d53e8d62d46e0c92d4504682d316a342d119f2d2cc663a72c8ed7c32c7644662c46766c2bc41b672b895bc02b87e9732b6264c42b5a57732b5842dd2ae907422a7cf7832a40e60a2a35dc6b2a23f4e02a11410629ecf39b29e3487529867656295c36c6293cc1c129118cb728fb3b4428e734462899f5ac2831dca627de9f9a27c75fc5279c9ff6278b7ca52780a9cb2757fe6826c654b826bde4b6268b58172688b817265d765726041914260301152557a55d254d36b024c759a924c2e8a5247802a92460f18623daaaca23a4a0682378220f2347de01233d998e231151c22281b2db226dbbd3223d153621833ea1211805b820ae5540
  | 7, 3 => 0x3d21c0753cc2683a3b8dcaae3b8d52153b6da7023b56b80b3b291b803af7f12a3ade35843aae1c583a268ca03a12801f399419c339722526396a3b8238dddf4338a4e2ad384b127a38474df53802b05036ff062336c2c6103675ac153652973f364a85543640714835eadfb335d2ac5935bfa31835aeeea3352a871635001e8d347febe2347c9b2f33fffd3633e13d6533d6b9ca33153461328181fc327dfa05324f69b53233e70f31cb1f3231aadfd9318571bc315db29d30fe51bb30f8a76830ea050630ca64e230aea02d3096061d305d900f2fb1afbe2fa77c282f704c042f54374e2f4f3ae72f3605002ea2529b2e9714002e7c20bb2e17c79a2df218ee
  | 7, 4 => 0x4ac5b9a749dd75b749c3ddf94982a83a497785d2493037e2492912ae48eba986485aadf048471d16483e998a481112b44800f8fb47c2e0ae472c79c246da2e1f46b775e8467995be466c38c6462596d545553f884519501c44b37bcb44ae4d9c446036eb4434ab204431e353439b689242d6718142d04324428bfec1426d23c9424d1e514234e402422a4e42421a610e41ee1c4e41d60724416b7ab1411d36194103243540cb0ceb40c821be40bd809d407773e1406ff8b6406732c94062af313fbea8f13f61959f3f0ca2f23f0028873ef440913ec7cde33ea11d6f3ea0d5ee3e4b1ee13e0eeced3dfc328b3df1af803de04a3d3dcb5fbb3da1925e3d2edc59
  | 7, 5 => 0x55fa010c55e5f96d556ff94e55699f645565e3aa54c5c3a154adaf9554ac18085490727554673e7c543192965430fa3953fe502253f1ac0b53b74a9a53a43993538940e053404fd4532551a9530a146a52dcf236528684325267e16f524d580d5205269551faa84251bceae6519206525127d968511d5b66510e3f3a50ffbcde50eeb69a50a3d09e50506ad3502d15dd50145d9c4ff6a63f4fd735c54f9b58fd4f475a144f3dc68f4f29c1194f03debe4e6d6ffb4e67cd534e282d064e2073a24e1c98494e04f6154d974eeb4d63dae54d5727714d4a826e4d05e4c94c83a5fa4c720bde4c5066e54bf834c04b96cca04b55cbb84b4d97c54afb74aa4af7ca63
  | 7, 6 => 0x653b971b6522b22b64dd1c6b64cd574764bc79c56368653462afc3ac627501436268a4d7625c6f01624cbc89621336b261d13c4461b037d96181971b6107235260c2b5c860ad96c66034169b601628c45fb2d2c55fa1511e5f57bf115f25781d5ef28c9d5e0501665dde03f45dd6adce5da43b845da35a4a5d7fd0725d635d785d4a518f5c8581a55c6f06355c4ac3c15b9022225b2f385c5b1480775aa98e8b5aa7eeb05a9addfb5a9269665a3f1ea55a25d20559c0a23559b96e775970d25d592af94a58fc3f3e58990b0c585fd3dc583a283457efe95c57b3b768578f333a578368f4577cac465772d45e5735511656b5173b56ab2ee35687a0ed563d0efb
  | 7, 7 => 0x720de1db71fe96ed71bb6861717e8f76713c407e70ff8aad70e2a20970da1b9170b77d75708c04e070607915705705596fc74e8e6fab23296f5f5f496f48ff2f6ed9ebf36e93a4626e8d91ff6e7094f26e295eb96e0c1c056def1a866dd475796d9c3f856d49040e6d0372a86cf31dd56cf2899a6cb6ebe16c7a0ca96c6033e76c4e73006b7f01cc6b76abaf6b47c2456b3c4b4b6b34f9f16b22d03f6acca3e369f72db069944ca76937a9b7691aaf9e690b415a68ba7f1368a1c6d26899a522686064eb68498fc86810395f67a364446782860067479495673f4c28672a0a2466e7107d6694eb3d668cee1765f834e665a7051765776d1f6566451d6554f947
  | 7, 8 => 0x816a332c812ca25780b0623380174aec7fd7b1b17fcfd85c7f842a1f7f7740317f7008067f570ff07ebd748f7eba98757e0913087dcc12ce7daa44867da9d3b97d475ee27d2177ed7d0d2faf7d08963b7cf320f27cd4ce537ca54b707c674eb07c6498817b6994847b4a25ea7b22aca07b2246947b205a2c7aad0ea97a6026a37a3ecb9479fca58d796f7775793b1da07915f6877913f1917911f3f07907e91678ea0c9a78975718786ac26e781937be77c5541b776d562d775bdef577174150770b5dba76f25705762fb63675fe789e75b65fd375ae762f7567283f74e74fc974d11cd3748714507480cfe873dba243737128997318b350730835df72d9e247
  | 7, 9 => 0x90b1d74c9003479a8fead0528fb8619e8f9568fc8f212ce38ef38f198edb91a18e9bbc688e8f31768e51afca8dd487ef8d9a8b918d73f3e58d32f1478cf93f138cd964bb8c31d0388bfcbcea8be6761c8ba7fbe18b74f7bb8b245c928af201d28aa6c8a88a3541e589d75b74896d434e88d88a2d88cdd0f9888c16d2884a06e7880948ff87ef607b875bae1686c8e14d86a83d23868151188645f2558624ab3a861c2e0f8612a8a985f82c1385dd500a85c497c985666c8385325e868505c93884d7d89f848f9194847892e4845ae46883ff17648369a583835e0f33833e19b88266625e82649a20824c38878225cf0181f99a1681cdd77881ab472f8189031a
  | 7, 10 => 0x9ef5815a9e7c33f89e4081b29e2701e89d68ba619d64cdec9d1992669d0e6ffe9cee39879ceb3ece9ce38a169c542b6c9bdb3efb9bab719c9b83b39c9b0cbe509ac1ef3e9a9a9c9d9a552cae9a26ea289a1ae87b9a0987eb9a08239c99d39a8b99bc7fb099a96ef6999572f6998ff080996f408d993a6305992f409d9886f9ef9854f47e983a80e497e1972497ad9c0c974e9e3497332a1497047a5c96ec295d96c8486896673857963183f7958b1c45955084d79537cc9694cea2a094a74baa937bc7e4933492f792dde49892cbdb9a92cbce0392b8bc0c9213dceb9210642891e919b991d10b0191a80fb1917a4b4e913362cd90faa97290f9253c90e847ba
  | 7, 11 => 0xaf31cc0faf2503aeaec6dd05ae74378cae46bcf3ae3a189dae168aa7acf8891eac65e7a8ac5d950eac5bd2c7ac523555ac51d2adac16f3faabef5dd6aafa63baaa9420a4aa5056b2aa0b4670a9f31830a9e134e3a9c9ca00a999d69aa97b9667a978411ba92d13a9a92a36fba920f00ca8c9f9b7a7d8b92da7bbf085a77c3381a7568edfa6c8dad4a6935b48a5ecd2b1a524f9b4a4dddfcfa4b76caea4b44592a49cd7efa49337c9a450281ba43abacaa3c5e85da3120dc9a2d4b0bba2d128c4a1bba7cca1b93244a12ecd69a10115e7a0d51631a05b8b69a01091ea9fefd77d9fb7ebb69fb7055e9fb5fd319f9cf68e9f90fe069f73db939f3403d49f138b6d
  | 7, 12 => 0xbc21c0afbc1a0e58bbc864ccbba811cdbb70eca8bb623642bb54d6dbbb34bab4baddd1ddba7e2584ba79e0acb9be1247b94cd0e8b9375b9fb89a4bd5b888e3f1b8644173b846c6edb8160f6db8154242b808e0acb7abe818b72d5cdeb711f975b6d3c395b6a0808bb678c9cab5f18713b5f12616b5efae6cb58fb84cb55bb435b530286ab4a02b07b4851212b46fb9e6b46c039fb424d3eab4098ec8b3d0126ab3cb00c7b2f84b19b2df2d80b2de4f3db28597f4b25bf4eab211a477b1b5e6b5b1a7239cb140fac8b13fee63b11e3baab09c4f08b08b28f8b03607c1aff48161afeeac91afebd166afd62177afa095e0af9c5338af7c2f46af750a15af586127
  | 7, 13 => 0xcd7830fccd2dcdf1ccc04787ccb0237dcc88d239cb82671bcb80b6cecb214f4fcb03894ccaeb44edcad91de0cabfb922caa26b02c9b46058c9909be1c945605bc8c84686c8bc9a67c8b54737c8783d8cc85513e3c7e261f9c7d73f91c7846e85c77327a9c75b8179c6db6c58c6418e2dc639282cc616139fc5c38ed1c5bcce23c5bbbe75c56630fac55a2346c53154c8c52be3f0c4566dbdc34bb051c2dfd697c1e6d52bc1e1c60dc1dcdf04c18604b2c1609695c0c99b53c0c6eaefc07bc497c01867f9bfee87bcbf9ad728bf9a88d3bf66fafcbf5b9cd7becc7e94be28f1fcbe16caf7bda6d551bd75f32dbd67066dbd2f0dafbcf52ed7bcf1d5a9bc4b637f
  | 7, 14 => 0xda5ed9cbda208f12d9c529f5d9b38a9fd9a0bd29d969bdaed92f797bd8b3a6c1d843d19dd7974617d76c6fbcd74b9fccd72631afd6d5ce41d6632f34d654ba97d64c5e49d600bbaed600ba5dd5fe0f03d5e00a53d5b7f70fd4a27a0dd40d082cd3e17c61d3ab40f6d39c51fed3462c4fd2f69725d2f4a8c9d2bbd396d2b1965ad296fdcfd28a48fcd275bea4d230cccfd202a09cd1d9204fd1d4c5dad1a91410d12c5fbfd10f5981d0f7e3fad0ca075ad0a2f2ecd065c1dad00db63ccfe7309acf7d1525cf0427b6cf038a5dcf007eb0cefcf6b9ceeac8afcea62b0ace7c4248ce77beb7ce4da72fce2f878cce29dc8dcdd1fc9ccd9d804ecd938fb9cd886acd
  | 7, 15 => 0xe776c717e7474b58e738a4c8e6c5a6a9e6ae014ce668c321e651a75de603d098e5fd3d0de5d3c32de5d2496ce5abbc3ae5a6d24de575d4bfe542d710e4d3fea7e4c4065ce4bd3646e4900f68e442af43e441dd62e403b329e3db78dee3bfddb6e3592ad3e32d1106e316f8cfe2f3e19fe2269ec9e2260533e20e9720e1e899f6e1da975ce1728d69e16874dae13de105e123dac1e0b0e007e08e32fbe062fcdbe01b008cdfc005fcdf7e4a35df358e02deea97d0deb1878ede93d05ade50faa1de4894d4de096a95dd4a099fdd455094dd1950dedcecf692dc9f5b07dc2300fedc198727dc185a64dbbbd8b2db8b9fa6db8828b0dac2a49adabef2eeda959f99
  | 7, 16 => 0xf55cc17ef53423d2f4959a9af47a2888f4694b06f40e2feef30b003af2801299f273dbfef264f621f25c94edf2536c16f2366f09f1ee5b8bf1e89c18f19ff405f15d236df1284784f0b3f493f08ed41ff05a6807f05630cdef452113ef3ced16ef23c38bef005496ee936416ee84adb0ee694049ee5c41c7ee573222ede7aa4cedb1d2a7ed8889f2ed853575ed5c2245ecb0752aec7e5dccec4ed445ec1a5c24ec1a55b1ebc656c8eb7388ebeb4787c7eb477ce2eb4741f8eb1411dceafa7790ead474f3eab89a10ea5ac554ea2a57a9ea29406fea0e9b62ea03d252e9d2a346e951c824e93ad1aee9220671e8773174e8599c24e83af8b5e7e1bd1ee7d97a98
  | 7, 17 => 0xfff0c7c0ffec08b6ffd52eb8ff797c13ff3a73d5fef7f654fee7a18bfecbb93dfeb3b67dfea3f76bfe628cd4fe0093cffdce4572fd9c6aa0fd714dd6fd3f3366fcead502fcb7da38fcb043e9fc79fb90fc792c06fc67ec09fc5978d2fc099805fbc6e395fb9fd784fb54d217fb4b1ffcfb44f4a7fb0291e7facfa180faa5578efa6d2ca9fa5467baf9c94e43f9b12052f99343e1f98e71acf9573119f914e6e4f8e64c69f8d8aad7f8b68fc1f87c35dcf874c9fbf85c5f4cf826e67af7f01294f7aedcd5f7ae3510f7a0e262f78595cbf766e720f75b0221f71f7e05f6be1b59f6b36b79f67ec7c5f639bf58f5ef30d3
  | 8, 0 => 0x13b0aa6913aaf2721398ef50137f559c13172ba712afea60127e0843120d0f3e12034bf411aa665d1147512f1134d98b10cf47f7100ddd37100673930fd78a7a0fc3b1df0f3ad1d20f0eb80d0ebf39420ea43b7c0e5d0d590d3268a60c96cc030c7ea7a60c773f860c5d09e50c51f0e90c3965cf0b19813b0b0609310ab35a530a7c280e0a7b81a90a79ceff0a6e173a09b19a35090539cd08f35af20878a5cf07c4f17b077d964b072f7f9a0703f3cf06e4b054069910f806313f6304c0635403ec7ec8039fa6b50335e21d02c61e3b029f3d030223e0970207384501dbcf080191971401701e9d012c952501203cb500ddf2a3009aa86a0028e6e600274461
  | 8, 1 => 0x2adb030f2a709c152a4383fa2a23fcd82a134ad929cf964b29c14690299e18fb295c36c6292cd5a028e371b928d33cda28ca801e279c9ff6278bc2742770017726c984a326bddde32629e4ba2603f20d257f0c5b254a64ef25050bbd24582c842406283b22643afd224ab559217a73ff20d53b2f20d44a152073dbac20413c61200b12611f714bb31f6c42e51f598dcd1f54e0291f1de2f31d4bb7dd1d29cf891cf51ab41cca14431c28a1b01bfa5e071b7a5e6c1afe2ed51a69146e19d9378519cec22119adf713191da05119056fde18d249fc18c949bb17beeb92179e9253168f19c115ecdf7b15c9f8f414e4c638143b447a13e03d4013d5d67113b9b299
  | 8, 2 => 0x44a1f9124464ac9d431145a4426ce2424210a9cf41bedf3841a8ab9b416b83fa4157e95441579f7d4129e34b40bb7374404f1c0b3fa2db913f6bf1183f50d7483f3c68383ea9d6383e70b6583dd5d1c13bef7fd43ac240543ab903833a4da21a39b58883394fb8b438b59803379bce5137839df33758d8c136703f8936407148360b263135d77e8e351f28e73517af4534f241283415ef49340a2dc333fa8a6f33b1eab83380ffa732f7a626326090e2321af598316461b030f8a76830be63352fd2bb572f636d592f407caf2ee480802ecb0af82e8161812e61dab42df218ee2de250752d9c2f0a2d4e7c4a2c54b4db2b7606152b61d0852b1fd4852b003471
  | 8, 3 => 0x5d2960755d220a4f5cf92bd15cd9d4965c99a7b05c5f392f5c4f4d0e5c09abb45b104e755b03cc9f5ad63cb15abc8ed05a3189ca5a079d6d58afec955709eed656cab36256bc14ea55deacc355b569575400471053af9a6d53ad0ab153a138d552f4ce4052c7434051e8ca48518776db5146eedb511d5b6650f2b44d50a3d09e4fd860234f3dc68f4f23b3f54ef8d9b44ecd20774ea4dd984d8b8bdc4c976bcf4c197ce34beff0934b9d19a84b8bd0864b7de2204a54e6164a225d6049a580014982a83a497785d248c49ed04881287348729a87485d335648262bfc47fcc98a47aa8650479eb2bf4747e7a84729fcca460f7327454ab35b451c491b44cc3312
  | 8, 4 => 0x73c806ee739aba4d7349f806722f1a60712eded37124643070c409cc704c1f88704437e3701382ee6ffb47d66ff842d26fe72bac6ecbe70b6e3f7d4d6def1a866dedef186ddf9bf86dc9ac696db13d6a6d7021b16ccba2d86c7230226c3fb0cc6c2af9786be59fe46ba28d866b70b38d6b6945db6aad1ab56a2305c3699823836990f250698745fb6905f1de67c3833566d67f9366a00faf668492776633c4bb65a3f96a65a0717364cd5747648b31c763c0dad3632cf8986256236e62407f8b61c4ca0961aab76f619d587e61437d3a60de9ed76034169b5ffebdc45fe8db155faa0f485f0070025ed814615ec4e5225e7aba4b5e76f40d5e46c38d5e10b92b
  | 8, 5 => 0x873a781286b3f4e8869920c38679d8ee863e8dca848e733984833e2e84554d6183eba4b28379858d8335bccb8315e72a82912c538269d18281cf418480bf2f2980761e00805cdfa18059a2527f4e6f717f1aac2e7e439ce07e29734e7e1a41d17dbe67387cd1c3137c6652a27bf5a68f7be7163e7baf2bcd7ba151157b71e4607b6994847b4f81ea7b338a227b0689127b0410d47ae5581c7a915ed17a4a86af79fca58d79eed83c79eac4a4796de2c778bbf1df78684b4e781bbe8877666fac7761408c77545ac177180559770394487656ba3b7646b1b37610422375ae762f75a33844753f1f667433b9e77432ac4a74211ddd73f2d57473ed845973d65445
  | 8, 6 => 0x9af4a6149ac5a49b9a24df759a1ae87b99f353819980045f99563c299953801d9909164598a02c339856c76d9838f14497f29c19973ed5bb971b78fa964ebfe196135d6e958b1c45956f33f794a40e8993ef512a92962d02924c0e4492271bc391d4f78c916cbbed90f9253c90f3b9b0906cc8fd9052b663904481bd9016997d8fd5b8278faf63b68f7e85b78f7e68f48e51afca8e2d228d8d8d8c8c8d7d2b808d6196138d3fc2168d1ef3018cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b46ae338af95f2b8af104c38abc432d8ab1aaa88a80765f8a31c075892a4b05891d8b73890870db88d988be888c16d2887f6e96878f7c00873abcfc
  | 8, 7 => 0xb4bc9425b3a73663b3294770b2fc440cb2eae545b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafe6373aafb0ccd5af1e1cf4aedf1bd4ae168aa7acf8891eac857047ac0707d9aba938e9aba72f48ab346810aaab0016aa8f5ebaaa83b7faa920f00ca9167427a8f285a3a854886da850758ba8249728a7a34756a7451c10a7325707a6ccf1cda6c36e48a641cd3da6132c8fa609bc34a5fc59b5a5b90342a4dddfcfa44f8f04a3bc95ada2dc573ea2856c09a22ad984a1893cd7a1227608a11191f4a0580e3aa01ea3699fdffdca9f7083209eb37de09e7fde839e57715f9e2ebeaa9d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a
  | 8, 8 => 0xcb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944ca6f605dca247a61c9c5b1c5c9a9074bc99aa012c95ae30ec93813c2c9317ce4c8056c20c78ef939c74fc98cc749d4ecc5b466f5c5abd254c4c3a943c3cac511c397e1d1c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c05ae385c01f313fbf6310eabf4b6b8dbe9151c1bd29a123bcfc50b1bceb6dddbca76cc7bc358b80bbe65413bba2bd47ba7e2584ba6412eaba5dd02cba193071ba0ff7aab9eb58bbb98e4a38b917cd8fb8a6039ab7f3667ab7687b7fb7304f88b6e81122b6c6f64cb6ad522db64c94f2b56f8e82b54ee1f2b5416367b521d7e2
  | 8, 9 => 0xe145aa89e0ad28e6e052c65fe01b008cdffc3c88df995cf2df7e4a35df333469deea97d0ded08536dec9a6b6de2301cddd94fcd8dd2676c2dc73032bdb9cc1d4daaf06cdda67937eda3e4308d9d7a6ccd980a4dad92f797bd8d3cd99d8bf007fd88972f7d76b586dd7575791d744e4e4d7310320d70629ebd6d9413cd6cc961cd64c5e49d5aec1f7d57b2f68d513ef94d4f48d21d4a70246d48b0d4ad4289873d4029aa7d303e22ad2ef3c3dd2e7ae7fd292fa8ed27afe95d18f0176d170931fd134612bd0ca075ad0a58c92d00db63ccf7e006aceeac8afcee4c0d7cea62b0acdfdc547cd75390ecd3d5fe9ccf611f9cbeb459bcbc2a3a1cb9ed109cb56f0a8
  | 8, 10 => 0xf886cad6f8213c27f7e6f7f4f7cf37def7705476f5fca222f5d284e5f589f083f52ca743f4ea3e47f4e5aef1f4a87c20f4a27137f47a2888f43ab31cf3f7ad9df2d80fa1f2d2750bf2b6077af2721ab8f2301733f1b3c92ff1551f9cf14b696af0fd7c3cf0c94cbff0144d17ef602a22ef56e089ef463ff4ee9ef714ee96c862ee936416ee573222ee4e9137ee43f5cfece089b5ec49cb77ec02065ceb9a0147ea5ac554e9c11186e9b0e5b2e955a311e905cf20e815afe5e7b46f4be7a23e5ee7923154e7474b58e6e03b4ae6c9add1e6b6c017e646e807e6351d4ae60659a2e5ccdce0e548998ee5439b84e4fa4eb6e4f1973be4ee52bee3e7eb29e3db6be9
  | 8, 11 => 0xff8781e4ff26a433fe1aa226fe02d276fcfd74c7fc959272fc566e63fc53be82fbd7cab9fbb7c077fba678c4fb7f6cb6fb443382faea3f8cfa7de376fa46cffdfa3b72c5f9f4cbb4
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe2409462e01b008cdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c136c21e2330be63352efa42272a92cbe4279c9ff6227957f719d9378513753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffffffffffffffffffff000000000000ffffffffff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff00000000ffff000000000000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0ffffffff00000000fff0000000000000ff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00000000000000
  | 0, 2 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000eae0eae0eac0eac0eae0eae0eac0eac0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0e0e0e0e0c0c0c0c0e0e0c0c0c0c0c0c0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccccccccccccccccccffffffffc0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000fff00000fff00000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0cccccccccccccccccccc0000cccc0000555555555555555555555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xffffffff0000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff00ff00ff00aa00ff00aa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaaaa000000000000
  | 0, 5 => 0x33333333333333333333333333333333f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c03333333333333333333300003333000000000000ffffffff00000000ffffffff0000000000000000ffffffffffffffffaaa0aa00aaa0aa00aaa0aa00aaa0aa00ffffffffffffffffffff0000ffff0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5cccccccccccccccccccc000000000000ffffff00ff00ff00ff00ff00ff00ff00ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 7 => 0xffff000000000000ffff000000000000ffff0000ffff00000000ffff0000ffffc0c0c0c0c0c0c0c0c0c00000c0c0000055555555555555555555ffff5555ffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaafff0000000000000fff0000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 0, 8 => 0x55555555555555555f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0fffff0f0fffffff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0eeeeeeeecccccccceeeeeeeeccccccccffffffffaaaaaaaaffff0000aaaa0000aaaaaaaa00000000aaaaaaaa0000000030303030303030303030303030303030
  | 0, 9 => 0xffffffffffffffff00000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fff00000fff00000fff00000fff00000cccccccccccccccccccccccc00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00aa00aa00ff00aa00aa00aa00fff0fff0fff0fff0fff00000fff00000
  | 0, 10 => 0xc0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0eaeaeaeaeac0eac0eaeaeaeaeac0eac0eeeeeeeecccccccceeeeccccccccccccfffffffff0f0f0f0ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000aaaaaaaa55555555aaaaaaaa55555555ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000
  | 0, 11 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffffff00000000ff00ff000000000000ff00ff00ff00ff00ff000000ff0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0aaaaaaaaaaaaaaaaaaaaaaaa000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffffccccccccccccccccccccc0c0ccccc0c0
  | 0, 12 => 0xcccccccccccccccccccccccccccc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff000000fffffffffffffffffff00000fff00000
  | 0, 13 => 0xffffffff00000000fff0fff000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ff00aa00ff00aa00ff00aa00ff00aa0055555555555555555555000055550000f0f0f0f0c0c0c0c0f0f0c0c0c0c0c0c000000000000000000000fffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 0, 14 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888e0e0c0c0c0c0c0c0e0e0c0c0c0c0c0c0cccccccccccccccccccccc00cccccc00f0f00000f0f00000f0f00000f0f00000
  | 0, 15 => 0xff00ff00ff00ff00ff00cc00ff00cc00000fffff000fffff000fffff000fffffffffffff00000000fffff0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffc0ffc0eac0eac0ffc0ffc0eac0eac0ffffffff00000000ffffaaaa00000000cccccccccccccccccccc8888cccc8888ff000000ff00ff00ff000000ff00ff00
  | 1, 0 => 0xccccccccc0c0c0c0ccccc0c0c0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a000000000fafafafafafafafafafafafafafafafa00000000fffffffffffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0000fff00000ff000000fff00000ff000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 1 => 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00ffffffff0000000000000000ffffffffccccccccccccccccccccffffccccffffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffffff0f0f0f0fffff0f0f0f0f0f0f0f0f0f000000000f0f0000000000000
  | 1, 2 => 0xffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000aaaa5555aaaa5555aaaa5555aaaa55550000ffff0000ffffffff0000ffff0000ffffffff00000000f0f0f0f000000000aaaaaaaaaa00aa00aaaaaa00aa00aa00ffffffffaaaaaaaaffffaaaaaaaaaaaaaaaaaaaa00000000aaaa000000000000
  | 1, 3 => 0xffff0000ffffffff0000ff000000ffff0000ff00000000000000ffffffff00000000ffff0000ffff0000ffffffffffff0000ffffffffffffffffffffffff0000ffff0000ffffcfcfcfcfcccccccccfcfcfcfccccccccffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 4 => 0xffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffffffffffffff00ff00ffff0000ff000000ffffaaaaffffaaaaffff0000ffff0000cccc0000cccccccccccc0000ccccccccffff0000ffff00000000000000000000ffffffff000000000000ffff00000000ffffffff00000000ffffffff0000ffff
  | 1, 5 => 0xffff000000000000ffff00000000fffffffff0f0f0f000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaaaaa000000000000aaaa000000000000ffffffffffffffffffff0000f0f0000055505550555055505550555055505550
  | 1, 6 => 0xf0f0f0f0f0f0f0ffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f00000000000000000000000000000f0f0f0f0f0f0f0f00000ffffffffffff0000ffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaffff0000aaaa0000ffff0000aaaa0000f0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 1, 7 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaffaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaafffff0f0f0f0f0f0ffff000000000000ffffffccffffffccffff0000ffff0000ffffffffffffffffffff0000aaaa0000ffffffffffff000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 8 => 0xffff0000ffff0000f0f00000f0f00000ffffffffffff0000ffffffffffff00000000ffff00ffffff0000ffff00fffffffffff0f000000000ffff000000000000ffff0000fafa0000ffff0000fafa00000000000000000000ffff0000ffff0000ffff0000ffff00ffffff0000ffff00ffffff0000cccc0000ffff0000cccc0000
  | 1, 9 => 0xffff00000000f0f0f0f0f0f0f0f0ffffffffffffffff05050505050505050505050505050505ffffffffffffffffaaaa000000000000c0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffff00000000ffffff0000000000
  | 1, 10 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffffccccffffcccc33333030333330303333303033333030fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaa00aa00aa00aa00aaaaaaaaaaaaaaaacfcfcfcfcfcfcfcfcccccccccccccccc00000f0f00000f0f0000ffff0000ffff0000ffff0000ff000000ffff0000ff00
  | 1, 11 => 0x33333333333333333030303030303030ffccffccffccffccffccffccffccffccffffffff00000000cccccccc00000000ff00aa00aa00aa00ff00aa00aa00aa00ffffffffffffffffccccccccccccccccffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 12 => 0xffffccccffffcccc0000000000000000ffffffff00000000aaaaaaaa0000000055555555550055005555555555005500fffffffffffff0f0ffff0000ffff000000005555000055550000555500005555aaaaffffaaaaffff0000ffff0000ffff0000000000000000ffff000000000000fffffffffafafafa0000000000000000
  | 1, 13 => 0xffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffff0000ffaa0000ffff0000ffaa0000ffffffffffffffff0000ffffffffffff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f00000f0f00000ffff0000ffff0000
  | 1, 14 => 0xcccc0000cccc0000ffff0000ffff000000000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfffffaaaaaaaaaaaaffff00000000000000000000ffff000000000000ffff0000ffffaaaaffffaaaa0000000000000000
  | 1, 15 => 0xffffffff0000000000000000fff0fff000000000fff0fff000000000ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffff00000000ffffffffffffffff00000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 2, 0 => 0xfffc0000fffc0000fffc0000fffc0000ffff000000000000ffff0000ffff0000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ffff0000a0a00000ffff0000a0a00000ffee0000ffee0000ffee0000ffee000000000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccfffffffff0f00000fffffffff0f00000
  | 2, 1 => 0xf0f0fffff0f0ffff0000ffff0000ffffcfcfcccccfcfcccccfcfcccccfcfccccffffffffffffaaaaffff0000ffff0000ffff0000ffff0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0ff000000ff000000ffff0000ffff0000
  | 2, 2 => 0xffffffff0000ffff0000ffff0000ffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeee0000000000000000ffff5555ffff5555ffff0000ffff0000ffeeffeeaaaaaaaaffeeffeeaaaaaaaacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfffffffffffffffff0f00000f0f00000fffffffffffffffffffff0f0fffff0f0
  | 2, 3 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffccccccccffffffffccccccccffffffffffffffffffffffffffff0000ffff0000eeee0000ffff0000eeee0000aaaa0000aaaaaaaaaaaa0000aaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaeeeeeeee00000000eeeeeeee00000000
  | 2, 4 => 0xffff3333ffff0000ffff3333ffffaaaa0000aaaa0000ffff0000ffff000000ff00aa00ff00aa00ff00aa00ff00aaffffccccccccccccccccccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 5 => 0xffff0000fffff0f0ffff0000fffff0f00000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffff00ffffff000000000000000000ffffffffccccccccffccffcccccccccc00000f0f00000f0f00000f0f00000f0fffffffffffffffffffffaaaaffffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 6 => 0x11111111333333331111111133333333ffffffff00000000ffffcccc00000000ffffffffaaaaaaaa0000000000000000ffffffffff00ff000000000000000000ffffffffffffffffffff0000ff000000ffffffffffffccccffff0000ffff0000ffff0000ffff3333ffff0000ffff3333ffffffffccccccccffffcccccccccccc
  | 2, 7 => 0xcecececececececececececececececef0f0f0f0fffffffff0f0f0f0ffffffffff00ff00ff55ff55ff00ff00ff55ff55ffff0000ffff0000ffffffffffffffff0000ffff0000aaaa0000ffff0000aaaaffffffffff00ff00ffffff00ff00ff00ffffccccffffccccffffccccffffccccaaaaaa00aa00aa00aaaaaa00aa00aa00
  | 2, 8 => 0xffffffffff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ffffff00ff00eeeecccccccccccceeeeccccccccccccffff0000ffffaaaaffff0000ffffaaaa00ff00ff00aa00aa00ff00ff00aa00aaff55ff55ff55ff55ff00ff00ff00ff00aaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 2, 9 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffaaaa00000000ffff0000000000000000ffff0000ffff0000ffffffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffaa00aa00aa00aa00ff00ff00ff00ff00ffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0f
  | 2, 10 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0fffffff0fffffff0ffff0000ffff0000aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaafffffffffff0fff00000000000000000ffffffffffffffffffffff00ffffff00cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000
  | 2, 11 => 0x5555000055550000ffff0000fffffffffffffffffffffff0fff0fff0fff0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0fffffffffffffffff0f0f0f000000000cccccccccfcfcfcfcccccccccfcfcfcffffffafafffffafaffff0000ffff000032323232323232323232323232323232ffffffffcccccccceeeeeeeecccccccc
  | 2, 12 => 0xaaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555ffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffffff0000ffffffff55555555555555555050505050505050ffffffffffffffff00000000ffffffffffff000fffff000fffff000fffff000f0f0f00000f0f00000f0f00000f0f0000
  | 2, 13 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eff00ff00ff00ff00ff00ff00ffffffffeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffff0000ffffffffffff0000ffff0000ffffffffffffffffffff0000cccc0000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff
  | 2, 14 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccffffeeeeffffeeeeffff0000ffff0000ffffff00ffffff00ffffff00ffffff00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0ff00fff0ff00fff0ff00fff0ff0055555555555555555555555500000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
  | 2, 15 => 0xf0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff333333333333333333333333000000000000ffff0000ffffffffffffffffffffffffffffffffff00ffff0000ffff0000ffffffffcccccccc0000000000000000ffff0000ffcc0000ffff0000ffcc0000
  | 3, 0 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0fffff00000000333333333333333333333333fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaaafafafafafafafafffff0000000000000000000000000000ffff0000ffff5555ffff0000ffff5555
  | 3, 1 => 0xc0c0c0c0ccccccccc0c0c0c0ccccccccffffffffccccccccffff0000cccc00000000ffff5555ffff0000ffff5555fffffffffffff0f0f0f0fff0fff0f0f0f0f0cccfcccfcccfcccfcccfcccfcccfcccfffff0000aaaa0000ffff000000000000ffff0000f0f00000ffff00000000000033303330333033303330333033303330
  | 3, 2 => 0xffccffcc00000000ffccffcc000000000000000000000000ffffffff00000000000000000000ffff000000000000ffff000f000f000f000f000f000f000f000f55555500555555005555550055555500ffffffffffffffff0000ffff00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030
  | 3, 3 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ccccccccffffffffccccccccfffffffffafafafaaaaaaaaafafafafaaaaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f30000ffff0000ffff00000000000000000f0f0f0f000000000f0f0f0f00000000
  | 3, 4 => 0xffffccccffffcccccccccccccccccccc55555555555555550000000000000000ffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeecccc
  | 3, 5 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeeffffff00ff00ff00ffffff00ff00ff00ffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccff00ffffff00ffffff00ffffff00ffff
  | 3, 6 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeff00ff00ff00ff00fffffffffffffffffffffffffffffffffafafafafafafafaeeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 3, 7 => 0xff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 3, 8 => 0xffffffffffffffffffaaffaaffaaffaaffffffffaaaaaaaaffffffff00000000fafafafa00000000fafafafa00000000eeeeeeeeeeeeeeee000000000000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa00000000
  | 3, 9 => 0xffffffffffffffffffffffffaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 3, 10 => 0xfff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fafafafafafafafa00000000000000000000000000ff00ff0000000000ff00ffffffaaaaffff0000ffffaaaaffff0000fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafa
  | 3, 11 => 0xffff0000ffff0000aaaa0000aaaa00005555000055550000555500005555000011111111111111111111111111111111000000000000000000ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0
  | 3, 12 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050ffffff0000000000ffffff0000000000ffffeeeeffffeeeeffffeeeeffffeeee55555555000000005555555500000000
  | 3, 13 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffaaaa0000aaaa0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaeeeeeeeeeeeeeeeecccccccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2e160585412a0e05828280950702c260604a8101612088194080b010400ca0e058281e0950702c1a0604a830160a0302541007008180aa040180802005
  | 6, 0, 0 => 0x3816020089812c000b0944801030158000e11808020604b0001c2101004340960003816220081812c000b8843c1b030258000e05808022004b0001c0b0f8040c096000101602050180ac000702c3c0103025800170e82c140604b0001c0b010040c096000101607008180ac000702c04010e0258000e05808361a04b0001c010306430096
  | 6, 0, 1 => 0x3816021881812c000702c0401180258000e108080c2f04b0001c0b170040c09600058160a0a0b012c000b8200e010302580021010040c2704b0001c020d81830096000381602030b412c00108780206160258002b0702c02060cb0002e1605828540960003816020085012c000b8a4160a0a0258000e058280c2804b00016020d8184e096
  | 6, 0, 2 => 0x381602008ec12c001583816020d8198001605828742c04b000080b010440c05600038160a0306412c000b8e4160a030258000e05808023804b0001c0b010046e0960005c2c0b008d812c000202c04350301580017020d004010330000803010040c0560003810020081812c000702c0433030258000e058c8020604b00056170b02c1a066
  | 6, 0, 3 => 0x3816010311812c000b8588a22008258000405808020002b05c7e0b05018880970005c0803010040cc00158384202008198000e05808860604b000840b01004820960003816020310012c000b8fc160d03025800170580802061f3000080b008183205600038161e1e81812c000b884041b1d8258000e05878023b04b0001c0b0100478096
  | 6, 0, 4 => 0x38164e008189ac00058780206138258004c058280c2c04b0001602008184e0960003816022581812c0007084040a030258000e12808020604b0002c0b250040c0960003816120081812c000702c3c010d0258000e24808020604b0001c0b01004340960005c900b0501812c000702c480103025800170b0281e1804b0002e16058288e096
  | 6, 0, 5 => 0xfc06020080012c000702c0458030258002b0b85816570330002e1605808ac0960005c2c0b050e812c000702c045503025800540594c020604b0002c0b01004a409600038a2020081812c000707802060c0258000e28008020604b0001c0200818300960013c2c0b010040cc000702c3c06178258000e058080c2f04b00056170b02c140f6
  | 6, 0, 6 => 0x2c04011d89c12c000b858160a2f825800040597804010330001c2100818320960005c421e1e81812c000700802062e8258001710878023b04b0001c0b2e0040c096000ac1c0b0f0040cc000602c0401030258002b0702c04010330001c0b01004b60960002c04010316812c000702c36060c825800171f82c140f04b0002e0b06818b2096
  | 6, 0, 7 => 0x19416020081812c000202c040103015800170b02c04013230002e210f0043409600058160d030b012c000702c3c0a030258000e05808140604b0001c0b0118c0c0960003804011d86012c000b8840206230258000e0581c020604b0001c0b310040c0960003816021d8bc12c000b8a4160d030258000e30808020604b0002e60058280c096
  | 6, 0, 8 => 0x5c160a0796412c00158381602008ed8000e059ac020604b0001c0200868300960003816020d0bc12c000b930160a0a0258000b010040c6a02b0001c69058280c096000388a020081812c0007084041b030258000405808022002b0001c0b270280c0960002c04010d09c12c000702c0468030258000e05808ce0604b0002e0b330040c096
  | 6, 0, 9 => 0x3804061786012c000702c0411030258000e05808027304b0002e3f059c80c0960003816021a81812c000702c0471030258000200818302704b0001c03010040c0960003816700501812c000b1bc160a030258000b010185e2704b0001c0b011b80c0960005c980b3701812c00071b40401030258000e05808026c04b0002e210f0185e096
  | 6, 0, 10 => 0x1e81602008ec12c001582c04010309d8000e05808f20604b0002c0b0503c58096000ac2e160582828c003c1dc0206160258000e05808020004b000561710878020660003816760081812c000702c040107825800171482c140f04b0001c0b0081832096000381602050ec12c00158381602008698000404008020602b0001c0b01004ea746
  | 6, 0, 11 => 0x5c7e0b0505012c000702c62060c8258001710878140604b0001c0b0f06c0c096000101602008680ac000702ca60a030258000e05809000604b000560e010040c18600038fe020081812c000b82c14063f0258000e05808141a04b0002e4c0582834096001f4161e0081812c00158381602030bd8000e059f0020604b0002e163d8080c096
  | 6, 0, 12 => 0x38160200a2812c004482d10010302580004058080c2f02b0001c0b0121c0c09600038040a0306012c000702c023b0c825800170b02c148604b0001c0b42804500960005ca01e0081812c00070843c0103025800840202c04010330002e16058040c8360002c040a0309c12c000702c020641025800174082c140604b000080b090040c056
  | 6, 0, 13 => 0xfc16930501812c000702c041b1d8258002b0702c040a03300056172602c140660003816010d06412c000702d100a03025800173c1dc020604b0002e21380280c09600038160200a4812c004882c040148025800170b02c148f04b00008020081830056000581602008191cc000702c048d030258008c0b858160d04b0002e160582916096
  | 6, 0, 14 => 0x3816061786412c000b82c04014a8258001705828285904b0007e0b090440c0960002c02060c89c12c000708404011d8258003f05808200604b0002e940580802066
  | 7, 0, 0 => 0x5c2c0b218340c0970005c1602468193e0970005d3c0b00818320970005c2c4e00818304d7000a41602008193a0970005d380b010040c0970002c04010326c580970005c2c0b4d0183209700058040a03060580970005c2c0225818300970005c7e08010040c097000a41c0200818300970005d320b01005300970005c2c03010040c0970025d2c0b010040c057000fc04010306058097
  | 7, 0, 1 => 0x5d480b010185e09700270160251818580970005c7e0b01004760970005c4202380040c097000001c0b0f0040c0960005c520b0100476a270005c2c0b271b80c0970005c080b00818320970005c16020081942097000ac2e160589002067000001c0b010040c0960005c2c0b12004b60970005c2c0b010440c0970005c7e0b0501832097002802c0b010040c09700058160200a2858097
  | 7, 0, 2 => 0x5d320b01005540970005c520b008683209700038160200818124d70005c980b00818124d70005d520b010040c0970005d2c0b010280c097000fc160200868120570005c2c69059b80c0970005c2c0b01005500970005c1c0b01004340970005c2c0b01028760970005c1602008194e0970005c2c0b012980c097000ac2e1605808021a70005c160617864b20970005d4a0b010040c097
  | 7, 0, 3 => 0x5c16b0008195e0970005c7e0b0110c0c0970005c520b0106c76097000ac2e4c05808020670005c7e0b01018800970005c2c0b270040cae70025c2c0b120040c0570005c2c0b050195a097000fc16120081812057000ac2e2905808140670005c08ac0580802067000381602440040c09700039560b010040c097000ac2e1605848020670005c02060c860b20970027016020086858097
  | 7, 0, 4 => 0x5c2c0b00819700970005c2c0b050196e0970005d6c0b5a8040c0970005d3878010040c097002107e0b010040c097000ac2e161280802067000ac2e1605ad0140670005c16020501966097000581c0b01004760970005c161e00818b20970005c2c0b01004000970025c2c0b01004340570005c160200ac95e097000ac2eb105808020670005c160200818b2097000fc1602008195e097
  | 7, 0, 5 => 0x5c1602008184e0970005d7a0b00a60320970005d780b010040c0970005d760b010040c0970005d740b010040c097000ac2c0b010280c2c70005c520b010040cb970005c080b010040ca270005c162200818b2097000ac2e160580896067000ac520e05808020670005c2c0b0112cb60970025c2c0b090040c057000fc1602498040c0970005816010d06458097000ac7e0b010040c2c7
  | 7, 0, 6 => 0x25c2c25010040c057000ad840b010040c2c70005c7e0b01004340970005c520b0100434a270005c2c0b0116c5e0970005d820b010040c097002112e1605808020670005d800b008183209700231620b01004820970002c04010d16458097002fc165300818b20970005c522101004760970005c2c0b00850320970005c7e0b120040c0970005c2cbe05808020970005c520b010040c9b7
  | 7, 0, 7 => 0x2701602030bc580970005c160200850b20970005c160200819369f7003202c0b010040c0970005c2c0b638280c0970005c520b030bc32097003181c0b010040c09700038160200818820970005c1602008198a0970005d880b010040c0970005d860b010040c097000fc1602030bc120570005c2c0b0118c340970005c160a030a0b20970005c1c0b010185e097000a41602008ec58097
  | 7, 0, 8 => 0xb8fc160200819980980005c520b0106c340970005d840b01004340970027004010306058097000ac2e0b00818325970005c52010306430097000ac2e160580996067000ac2ea405808020670005c2c0b090280c0970005c16ca0081992097000fc040103060120570005c1601030655e0970005c1c0200818300970005d6c0b380040c0970005c7e0b090040c0970025c2c0b0112c0c057
  | 7, 0, 9 => 0x5c2c0b013480c0970005c160200819a20970005c7e25010040c0970005c520b010040c097000581c0b01004340970005d620b010280c0970005c160200819a00970005c1602008199e097002302c0b011045e0970005c2c0b008c0320970005c520b0100438097003382e1605ad0020670025c2c0b010185e0570005c980b010280c0970005c2cac01005140970005c2c0b008a19a097
  | 7, 0, 10 => 0xfc160205018580970005c3a0b010040c0970005c7e0b0112c0c0970027016770081858097003581c0b010040c0970005c2c0b01019aa0970005c2c0b27028340970005c2c25010280c0970025c2c0200818300570003816d4010040c0970005c520b0f0040c09700278160200818580970005c162e00818b2097000ac2e160580802d3700058160617864580970005c2c0b011a034097
  | 7, 0, 11 => 0xfc160200b740c0970005c7e0b270040c4d70005c520b110040c0970005c160218818b20970005c2c6905828340970005c7edc010040c09700010160200818580970005802060c860580970005c2c0b1736c0c097000a41c0b010280c0970005c1602008c0b20970005db40b01004340970005c2c0b00819040970005db20b0100434097003602e160580802d770005c520b0f8040c097
  | 7, 0, 12 => 0x5c160219818b20970005dc20b010040c0970005c5223010040c0970005c163200818b20970005c2c0b010040ce070005c161e008193e0970005c2c0b01019be0970005c2cde058880c0970005db20b090040c0970005c2c210f0040c0970005c520b010185ea270002c04061796458097002441c0b010040c0970005c522101004340970005c2c0b010cc1e0970005c1602008193e097
  | 7, 0, 13 => 0x5c160200a61c60970005d6245010040c0970005c520b0501850097000ac1c0b010040c0970005cd24c058280c0970005c52020081830a270000802060c1645809700058161e00818580970005c520b010044c0970005d3c0b01005140970005c2c0b0120028097000a416020086858097002fc520b298040c0970005c160200819c4097000001c0b0100476096003187e0b010040c097
  | 7, 0, 14 => 0x5c1602008993e0970005d480b010280c097000ac7e0b010040c057000ac2e0e05808020670005d840b010185e0970005d2c0b00818320970005816220081858097000ac2e1605808025b70005c2c0b01005ca0970005c160200819360970005c520b01004280970005c2c0b008ec3209700038160200818500970005dc80b010040c097000581602008184e0970005c2c023181830097
  | 7, 0, 15 => 0x58160a030a0580970005d380b0128c0c0970005c1602008ecb2097000ac2ee805808020670005c520b010040ce770005c2c0b011b8340970005c52020d818300970005c2c0b012340c0970005d840200818300970005c520b010185a097000ad380b010040c2c7000581c0b010185e097002302c0b01005cc097001e8520b010040c097000ac2e29058040c1970005c160a03064b2097
  | 7, 1, 0 => 0x5c2c0b498280c0970025c2c0b01004b605700058160200850580970005c2c0234018300970005c2c45010185e0970005c160200819d40970005c520b170040c0970005c2c0301004340970005db40b010185e0970005db20b010185e0970005c16010306566097000581c0200818300970005c2c0b21818320970005c2c0b3802834097002f4160200a60580970005c2c0b00819d2097
  | 7, 1, 1 => 0x5dde0b010040c0970005c2c0b00819dc0970005db402008183009700058f00200818580970005db20200818300970005c520b01004600970005c7e0b01005da0970005d380b01004340970005c5221010185e09700300160200818580970005c2c0b760040c0970005c2cde058b80c0970005c2c4e05018300970005dd60b010040c097000581602008193a097000ad18160580802417
  | 7, 1, 2 => 0x38160200819300970005c520b010cc0c0970005de40b010040c0970005c520b190040c09700270160200819e20970005c520b010040cf070005c2c0b010400c097000001c0b01004340960005c2c020d0bc300970005c2c0b0104434097000a41602030bc580970005c160221818b20970005c520b010c40c0970005c160203100b2097000ac2c0b00818322c70005c2c03090040c097
  | 7, 1, 3 => 0xac2e1605808c6067003e01602008195e0970005c2c0b650280c0970005c2c0b0086832097000ac2e3f05808020670005c7e0b01004b60970005dee0b010040c0970005c2c0b01005ec7470005dea0b010040c097000ac160200818b22c70005de80b010040c097000a4040103060580970005c2c0b090440c09700058162e00818580970005c2c0b013cc0c0970002c0401032bc58097
  | 7, 1, 4 => 0x5c2cfe058280c0970005dfa0b010040c0970005c2c0200819f80970005c520b010046e0970005c2c0b0106c76097000fc160205018120570005c1c0b010280c0970005c162400818b2097000002e210f0040c096003ec563f058080206700058160218818580970005c2c6d010185e0970005c2c0b01028b60970005c2c0b01005f40970005c160200819f2097000581602008c058097
  | 7, 1, 5 => 0xac2e290580836067000ac2ec20580802067000002e16058282809600038160200818320970005c980b00818320970005c720b010040c097004007e0b010040c097000581602198185809700058163200818580970005c160200868b2097002701602050185809700010160200818120570005c520b0501832097000fc16020081812ff70005c520b01004700970025c1c0b010040c097
  | 7, 1, 6 => 0x5e080b010040c097002307e0b01004820970005c080b010040c0570005c161200818b20970005c520b0f004760970025c7e0b010040c0570005c520b0100478097000001602008184e0960005e060b010040c0970005e040b010040c0970005c2c0237018300970005d620b00818320970005c2c03010185e0970005c520b01004760970005c2c0b014040c097000581602008e858097
  | 7, 1, 7 => 0x5e140b010043409700424167000818580970005e100b010040c097000fc16010306458097002302c0b0102882097000ac2e1605808d00670005c2c0b09004000970025c2c0b010280c0570005e0e0b010040c0970005c520b0f0f40c0970005c2c700501830097000ac2f0605808020670005c2c2500818320970005c7e0b014140c097000ac2c0e05808020670005d380b010185e097
  | 7, 1, 8 => 0x5c520b0110c0c0970005c2c0b8701832097000ac2e1622808020670005c520b01018800970005e1a0b010040c097000ac2eda0580802067000ac2ed9058080206700058160a03064580970005d380200818300970005c2c0b011d45e7470005c1602008ed3e097000001c0b010185e0960005e180b010040c0970005e160b0081832097000a41c0b0081832097000ac2e160593814067
  | 7, 1, 9 => 0x2c040a03164580970005c2c0b270041e4d70005c160225818b20970005c2c0b888280c097004401c0b010040c0970025816020081858097000001c0200818300960005c7e0b038040c097000ac2e2910808020670005c2c0208818300970005c2c0b012680c097000581602008ec58097000ac2e1605808342f70005c16020081a1e0970005c4a0200818b2097000ac2e163482c14067
  | 7, 1, 10 => 0x25db20b010040c0570005c2c0b01200340970005c080b010040c0970005c2c0b010040d1570005e280b010040c0970005c2d1305808020970005c164e00818b24d70005c520b008188c0970005c2c0b0103c5e097000ac2e1601004341870005c520b010280ca27000ac520b010040c2c70005c2c0b014480c0970005c7e0b0118c0c0970b8fc160200818880980005d380b3b8040c097
  | 7, 1, 11 => 0xac2e163680802067002302c0b01460020970005c080b01004400970005c520b01004340970005c2c0b18868320970005c2c0b010005e0970005c2c0b29828340970005c16020081a2e0970002c0401032cc580970005d480b008183209700058160221818580970005c520b120040c0970005c2c0b11004127470003816028b0040c09700058160203100580970005c2c0b0106c34097
  | 7, 1, 12 => 0x4701c0b010040c0970005c160200818d40970005e360b010040c0970005c7e0b011a00c097000ac2e1605808dc0670005c2c0200800300970005c980b012000c0970005c1602808195e09700270160200c6858097000387e0b010040c0970005c520b0f00434097000a41c0b010040ca270005d840b010280c097001f4520b010040c0970005c2c0b00c64320970005c900b010040c097
  | 7, 1, 13 => 0x5c7e69058280c0970005e420b010040c0970005c7e45010040c0970005c2d20010040c097000ac2e1605c7c0206700058162400818580970005c1602008693e097000ac2e160180802067000ac2e16059c01406700058160251818580970005c2c0b8f0040c0970005c7e0b270280c097004741c0b010040c097000581c0b010280c0970005c2c4c058280c0970005c520b090040c097
  | 7, 1, 14 => 0x58080b010040c0570005c2c0b010044c0970005c7e0b014900c0970005c7e34010040c097003187e0b0100434097000a41c0b0106c0c09700058160200868580970005c2c0b918040c0970005c2c45010280c097000ac2e9c05808020670005c7e0b010685e0970005db40b010280c0970005816020081a440570005db20b010280c097000fc060200818120570005e14020081830097
  | 7, 1, 15 => 0xfc160208818120570005c520b0112c0c09700058161200818580970005e520b01004760970005c2c0b01006500970005c16020081a4e0970005c7e02008683009700000560e05808020660005c7e0b5a8280c097000ac2e16010185e187000ac2e1605808220670005e4c0b010040c0970005c2c020081a4a0970005c5221010280c097002f41c0b010040c0970005c5225010040c097
  | 7, 2, 0 => 0x5c520b010040d2c70005c2c0b010185a097000381602009d40c097002c416020081858097001e82c0b010040c097000ac2e16058040c1970005c2c0b0096c320970005c520b270040c4d7003641c0b010040c0970005c2d2b058080c09700130160200818580970025c2c03010040c0570005c160200869360970005c16700081a540970005c2c020506830097000a416020501858097
  | 7, 2, 1 => 0x5c2c6d010280c0970005c1602008195e0970025c2c0b010440c05700270160103064580970005c2c5305018300970005c520b0f0185e0970005c16020081a5c0970005c16020081a5a09700039580b010040c097000ac2e1605808020f7000584a0200818580970005c7e6d010040c097000a41c21010040c0970005c2c020d81830097000fc160103064120570005c1c0b0081832097
  | 7, 2, 2 => 0x5c2c21010185e0970025816020081812057000ac2e1605808020070005c5251010040c0970005c521e00818300970005c7e0b380280c0970005e640b010040c0970005e620b010040c097004c01c0b010040c097000ac2e0b010040c5970005c5250010040c0970005c2c3103064300970005c16020096cb20970005816022581858097004bc160200818580970005c7e0b011b80c097
  | 7, 2, 3 => 0x4e41c0b010040c0970005c7e0b0100670097003187e0b010185e0970005c2c0b0101a6e0970005c7e0b010d40c0970005c2c03010280c097004d8520b010040c097002302c0b00904320970b8fc160200818133580005c2cac010040d3470025c2c0b0081832057000fc1602008001205700058164e00818584d70005e660b010040c0970005c7e03010040c0970005c1602030bd3e097
  | 7, 2, 4 => 0x5c520b011600c097003187e0200818300970025c160200818b20570002c0401032cc120570005c7e0b01004ea7470005c7e02030bc300970005ca202008193e0970005c7e0b010440c0970003816020081812a27004f02ec205808020670005d380b010280c097000ac2f0a05808020670005c16020081a760970005c0808010040c097004e81c0b010040c0970005c0401030613e097
  | 7, 2, 5 => 0x2fc2c0b498040c0970005c520b0081832a270002c02060c964580970029016020081858097000ac2e3f05808021a70005c2c0b0081a80097003647e0b010040c0970005c2c0b01028ea7470025c2c0b01004000570005c2c0b9f818320970005c1602030bd36097000001c0b010280c096000002e4c058280c09600058173e050185809700230160200904b20970005c2d3d010040c097
  | 7, 2, 6 => 0xac2e160580900067002302e16058880209700000080b010040c0560005db203010040c0970005c2c020081a860970005c7e0b010041e0970005c2d42010040c0970005d800b170040c097004742c0b014600c09700058167700818580970005c040103061360970005c2c0b012285e0970005db40b011b80c097000ac2e1605808141a70005c7e0b00818320970005c2c0b0100682097
  | 7, 2, 7 => 0x5c520b01004b60970005c520b0d818320970005c7e0b01004000970005d840b00818320970005c160231818b20970005c2c0b0f004760970051c2c5e010040c097000ac2e160594c140670005c1c0b0106c0c0970005e8c0200818b20970005d2c0b010040c097000ac2ec205808021a70005c2c0b010281e0970005c7e0b015140c097000ac2e1605808360670051016020081858097
  | 7, 2, 8 => 0x5c16020081a9a097000fc160200819cc097002302e160582850097000581c0b00818320970005c520b2e0040c097000ac2e2905878020670005c2c4501458020970005c2c0b01028000970005c2c0b01530020970005e960b010040c097000ac2e16a5008020670005db20b010440c0970005e920b010040c0970005816530081a90097000ac2e290580802067000ac2e16058c40c197
  | 7, 2, 9 => 0x5c1c21010040c0970005c2c0b270281e097000ac2e160580aa20670005c2c450081832097000ac2e0b010040c9f70005ea00b010040c0970005db40b0081832097000ac2e1610808020670005db20b0081832097002fc2cfe058040c0970005c520200818ba0970005c16020081966097002fc1c0b010040c097002fc2e4c058040c0970005c2d4f058280c0970005e9c0b010040c097
  | 7, 2, 10 => 0x230520b010048209700058160200d56a8097000ad8c3f0580802067000ac2ee10580802067000ac2c0b010040c2c70005d380b01006340970025c520b010040c0570005816020096c580970005c522100818320970005c2c0b010040d5370005c160234018b20970005d3c0b0100434097005481c0b010040c0970005c2c0b0d0bc32097000ac2e3f058080c2f700038160200818b2097
  | 7, 2, 11 => 0x5c16020d0bcb20970005c2c0bab8280c0970005cd20b05018b20970005db20b01004000970005c8a0200818b20970005c080b01004340970005c2c010d06430097000ac2e3f010040c1870005eac0b010040c097000a4160103064580970005e280b0100434097000ac2e1605a1402287002707e0b010040c0970005c7e0b010283409700038160200818580970005c164e05018b2097
  | 7, 2, 12 => 0x1f42c0b010040c0970005c7e0b298280c0970005c2c0b0101ab20970005c520b310040c0970005c520b010ec5e097000ac2ec2058080c2f70005c7e0b0106c0c097000381602008184e0970005c2c0b015600c0970005c7e0b012000c0970005c840b010040c097000ac2e0b010040c9b70005cc00b010040c0970005c520b0106c0ca27000ac2e16010280c1870005c5261010040c097
  | 7, 2, 13 => 0x5c1662008193e0970005c2c0b11004340970005c2c4501004ea0970005c2c0b0156c0c0970005c520b0118c0c0970005c2c0b090040c0970005c2c0b050181e0970005c5202008ec300970005eb40b010040c0970005c2c03010440c0970005c2c6d0081832097000ac2ec2010040c1870005c7e0b1881832097000ac2e1605808028a70005c04010d060b20970005c2c0b0f00434097
  | 7, 2, 14 => 0x5c160200ac8b2097000581c0b0106c0c0970005cda0200818b20970005c16b000818b20970005c2c0300818320970005c7e21010040c0970005ec20b010040c0970003816020f0040c0970005c2c0b0501ac00970005c5221010040ca270005c16020081abe0970005d620b010040c0970005c2d5e058280c0970005c2c0b095740c0970005c520b0f0280c0970005c2c0bae0280c097
  | 7, 2, 15 => 0x5c7e0b42804500970005c520b011a00c0970005c167005018b20970005c520b0119c0c09700058160231818580970005e160b010040c097000a41c0b010040c097000fc160200818580970005816020081ac4ff70005d380b0081832097000a416020081858a270005c160237018b20970005c1602050193e0970005d3c0b010185e0970005c2c21010280c097002fc2c0b2980434097
  | 7, 3, 0 => 0x5947e0b010040c0970005c52210106c0c0970005c2c0301004000970005d800b01004340970005c520b270280c0970005c2c0b014380c0970005c2c0b009d4327470059016020081858097000001c0b00818320960005c080b010185e097000a41c0b0f0040c0970005c2c0617864300970005c060200818b20970005c2c0b01006c60970005c2c0b0881832097003187e0b010280c097
  | 7, 3, 1 => 0x5c160208818b20970005c160205019360970005c520b010685e097000a416020d81858097000381602008193e0970030816020081858097000581c21010040c0970005c5269058280c0970005c080200818300970005c5245010040c097000ac2e16058043419700058160200906cc097000ac2ef7058080206700038164e010040c0970005c7e020501830097004742e16058880c097
  | 7, 3, 2 => 0x5c5202008683009700058160234018580970005c2c0b17004340970005c2c0b0102914097002302e1605808860970005c2c0b0083c320970005c1602008695e09700038160200818127470005c2c0b01044000970005c2c0b015a40c0970005c160200da2ce0970005c980b01004280970005c1602009d4b27470005c7e0b010051409700038d20b010040c0970005c040617860b2097
  | 7, 3, 3 => 0x5c2c0b0080032097000588a020081858097004d82c0b010040c0970005c2c0b174580c0970036816020081858097005ac16020081858097000002e16058340c09600364160200818580970005ed40b010040c0970005c160103064b2097000ac2e2905808023b700058164e05018580970005c2c51010040c0970005c2c1e0081830097000ac2e0b01004345970005c2c0b9f0280c097
  | 7, 3, 4 => 0x5c2c0b015b00c0970005c2c0b010cc340970005c526d010040c0970005c2c0b19004340970005c2c0b05018880970005c520b01004d8097000ac2f080580802067000a442020081858097000fc165e010040c0970005816020d0bc5809700038160200818120570005c16020083cb20970005c2c2200818300970005c2c0b010063209700058d20b05018580970005c2c0b010c434097
  | 7, 3, 5 => 0xac2e9e0580802067000ac2e16058185e19700058de0b010040c0970005c2c0b01005da0970005c5203010040c0970005c520b380280c097002241c0b010040c0970005c2c0b0081adc0970005c2c0b010505e0970005c520b011b80c0970005c160200800b20970005804010d06058097002fc2c5300818300970005c2d6d010040c09700038160200819200970005d7a0b012605e097
  | 7, 3, 6 => 0x5d2c0b120040c09700058da0200818580970005c7e0bb80040c0970005c520b01004e60970005c2d4201004340970005c2c0b0506832097000ac2e3f05808140670005d80020081830097000001c0b0106c0c0960002c0401032cd5e09700058160200c68580970005c520b011c40c0970005e120b3800434097000381602380040c0970005c2c0bb78280c0970005c7e0b0086832097
  | 7, 3, 7 => 0x58167005018580970005c2c0bb98040c0970005c2d72058280c097000fc16020081812b970005c2c0b01006e20970005d2c0b01004340970005c520b01004ea747000ac2e0b010185e59700058160237018580970005c5202030bc300970005c52c205808020670005c520b010440c09700280520b010040c0970005c1602030bd5e097000ac2e040580802067000ac2e160081832187
  | 7, 3, 8 => 0x5c520b01028760970005eec0b010040c097000ac2ec20580814067000ac2e020081830597000ac2e160587802067000fc160200818120570005c1c0b010040c0970005c2c2e0081830097004a41c0b010040c0970005806020081858097005d41c0b010040c097000ac2e2905808021a70005c2c0b010c05e0970005c160205068b20970005c0401030615e0970005c2c0b010040d747
  | 7, 3, 9 => 0x3816026d8040c0970005c2c0b0136c0d7970005c2c0200818ba0970005dd00b010040c0970005c16020d818b20970005ef00b010040c0970005c2c0b01068800970005c160240018b2097000001c21010040c0960005c1602bb818b2097002801602008193e09700270160200818580970005c2c0b69018320970005c1c0b0f0040c0970005c520b00818320970b8fd580b010280c098
  | 7, 3, 10 => 0x25c2c0b010040c0570005c2c3200818300970005c2c2100818320970005d2c25010040c0970005c520b3b0040c0970005c163103064b2097000581602009d458747000580406178605809700058160208818580970005c165305018b2097005ec2e2905808020670005ef40b010040c0970005c520b010041e097000ac2e1605888020670005c160200869660970005c2c021881830097
  | 7, 3, 11 => 0x51c1c0b010040c097000ac2ebd05808029870005c2c0b008196e4d7000ac2f260580802067000ac2e16058280c287003187e0b008183209700058160103064580970005d2c0b0112c0c0970005c7e0b030bc32097000a41c0b01004760970005c520b0100400097000ac2c0b01004342c7000ad7e160594c020670005e200b0f0040c0970005c1601030653e0970005c2c021981830097
  | 7, 3, 12 => 0x5c2c0a03064300970005d2c0b010185e097000ac2ec005808020670005c2c0b310040c0970005c2c0b010ec5e0970005c520b3e0040c0970005e127000818300970005c7e0103064300970005c2c0b0101af80970005816020083c580970005c420200818b2097000ac2e1605808021470005c2c0b12004340970005c080b038040c0970005d3c0b010280c0970005c520b011e40c097
  | 7, 3, 13 => 0x5c7e0b0f0040c097002301c0b010040c0970005f000b010040c0970005c520b0f0040ca270005c1685008a0b2097000ac2e29058080c2f700058160200800580970005c2d46010040c0970005c7e0b010040c09700058173e0081afe0970005c520b010040ca27005f87e0b010040c0970002c040103164580970005c160103065360970005c080b010280c0970005c2c0b01006fa097
  | 7, 3, 14 => 0x5c7e0b01004400970005ca80b010040c097000ac2e29010040c1870005c527f010040c097000ac2e16058b8020670005c040a03060b20970005c080b010040d81700320520b010040c097000ac2e0b010040caf70005c520b01028340970005ec80b010040c097003ec7e0b010040c0970005c2c0b00a283209700270f00200818580970005c2c0b09004340970005d2c020081830097
  | 7, 3, 15 => 0xac2e1605808023070005d840b010040c0970005c520b012000c09700039bc0b010040c097000101c0b010040c09700318160200819660970005d620b01004340970005c2c25120040c0970005c520b010040d8370005c1602008193ea270005c7e0b110040c0970005c2c0b010070409700428160200818580970005c160200818fc0970005c1602030bd660970005c980b0100434097
  | 7, 4, 0 => 0x5e0c0b010040c0970005c2c020081b0c097000581c0b010040c0970005c16020081b0a097000fc160200868580970005c7e0b918040c097002fc7e0b298040c097000ac2c0b010185e2c70005c520b0f06c0c0970005c520b298280c0970005c04010306166097000ac2e16058086206700038160200818760970005c2c0203100300970005c160200a28b20970005c2c0b0101b08097
  | 7, 4, 1 => 0xac2c0200818302c70005c2c0b0101b100970005c2c210106c0c097000002e16058281e0960005c42020f0040c0970005c7e0b05018500970005816020506858097000581c0b0f0040c097000ac2e160580866067000ac2e16058c8020670005c2c0b0112c340970005c520b18818320970005c16020081b0e097000a41c0b0100434097000107e0b010040c057000381602298040c097
  | 7, 4, 2 => 0x5f140b010040c097004241c0b010040c0970005816020d818580970005c2c0b010282809700058160240018580970005f120b010040c0970005c520b00819040970005c2c690598c0c0970005d7a0b01029300970005d020b010040c0970005db40b010040c0970005ed60b010040c0970005c7e0b01004280970005c2c0b27004344d70005db20b010040c0970005c16020d8193e097
  | 7, 4, 3 => 0x581602c7818580970005f1c0b010040c0970005c2c0b090185e097000a4160200818580970005816310306458097000ac2e16058280c1970005c52210f0040c0970005c16020081b1a0970005c2d8c058040c097000ac2f09059c00206700058165305018580970005c2c0b014900c0970005c2c34010040c0970005c2c240081830097000ac2e3f058040c1970005c2c0b0162c0c097
  | 7, 4, 4 => 0x5c2c1200818300970005c1602050195e0970005c1c0b01004760970005c16ca05018b20970005c16010d064b2097000ac2e9605808020670005c4202008193e0970005c2c0b01004eb3570005d2c0b01004b60970005c980b010185e0970005c7e0b170040c097000ac2e1605808023b70005c520b42804500970005e8c02008195e097000a4161e00818580970005c2c250112c0c097
  | 7, 4, 5 => 0x5c2c25010185e0970005c2c0b01007260970002c04010327c580970005c16020081b2409700058420200818580970005c7e0b0100460097000ac2e0b010280c597004742c0b013740c0970005c520205018300970005c520b008ec320970005c2c0b0100722097000ac2ec2058040c197000a41602008184e0970005d620b010185e0970005c2c0b0101b20097002fdb40b298040c097
  | 7, 4, 6 => 0xa41c0b010185e0970005c160200819379970005c520b01005140970005c2c0b0501b30097004742d97058080c0970005d62020081830097000fc1602030bc580970005c2c0b0102860097003ef2c1605808020670005c2c0b0100564097000fc16020081b2a09700038160200818340970005c2c0b580040c0970005c2c0b01004d80970005c7e0b010c40c0970005c2c0b0501b28097
  | 7, 4, 7 => 0x5c080b010d40c097000381685010040c097000581685008a0580970005c2c0bcd0040c0970005c160280818b20970005c7e0b010cc0c097000ac2e0b010040cb37000ac2e1605808860670005c520b012340c0970005c7e0b190040c0970005c2c690582828097000ac2e16058080c407
  | 8, 0, 0 => 0x5d380b010040c097a3858160200818580980b858160200818133580b85816020081b3a0988e85c2c0b01004340980b8fc16d4010040c0980b8581602ce0040c0980b82c0401b4018b20984605c520b010040c0980005c2c03010040c0970b858179b010040c0980b85816020081ac40980b858160103068320980005c2c0b380280c0970b8587e0b01004340980b85804010306430098
  | 8, 0, 1 => 0xb858160200e780c0980b82d0a0200818b20980b8a42c0b010040c098000ac2e1605808021a70b85816028c0040c0980b858165e010040c0980baf42c0b01004340980b8a4160200818760980005c2c0b01004ea747000001c0b010040c0960005c2c02030bc300970005c2c0b010440c0970b8a5bc0b010040c0980b82c040103068b20988e85c2c0b014580c0980b85816850081832098
  | 8, 0, 2 => 0xb8581602009d4340980005c2c0b010041e0970b82c040103166ce0980b858164e010040c0981585c2c0b010280c0980b8fc160200818500980b8581602d00040c098a385c2c0b01005140981585c7e0b010040c0981585c2c0b010040c9880b85b3e0b010040c0980005c2c0b00818320970b8a42c0b0f0040c0980b8a41602298040c0980b82c0401031655e0984605816020081858098
  | 8, 0, 3 => 0x5c2c0b01004000971585d840b010040c0984b85c2c0b01004b60980b85817a4010040c0980b859560b00818320980b8587e0b010185e0980b859580b01004340980005c160200818b20970be8c2c0b010040c0980b858051600818300980bc24520b010040c098d105c2c0b010040c0980b8581602008193e0985f85c2c0b380040c0980b37816020081858098d085c2c0b010040c098
  | 8, 0, 4 => 0xb82d940200818b20980b85816020081acc0980b858160200819360988e85c2c0200818300980baac160200818b20980005e140b010040c0970b82c040103164124d80b85816020081812b980b8587e0200818300981585c2c0b010040c1980b85816020081813a580b85816020081a900980b02c0453008185809815a5c2e160580802068630587e0b010040c0980b858160200819ec098
  | 8, 0, 5 => 0xb8a41685010040c0980005c2c0b01028340970b858160200d540c0980baf42c0200818300980b8fc160200819300980b85816020081b300980005c7e0b01004340970b85816020081b28098000ac2e16058080c2f70b85816020086813a680b8a4160200818340980b85816020086812a280baf42c0b010185e0980bce42c0b010043409884858160200818580980b85816020081812058
  | 8, 0, 6 => 0xb8fc160200818138184b85c7e0b010040c0980b85804013a818300981585f2c1605808020680005c2c0b298280c0970b02c040103068580980b859580b010185e0986305c2c0b00818320980b85816010310432098a385c2cac010040c0980b85816023a8185e0980b858160205019300986705c2c0b010040c098000ac2e16010040c1870b8581602088040c0980b858d20b0100428098
  | 8, 0, 7 => 0xbca42c0b010040c0980b02c0401030b2a80980b8581602d50040c098bf05c2c0b010040c0986305c160200818b20980bea42c0b010040c0980b82c040103104b20980bea0160200818b20980005c520b0f0040c0970b02d0a0200818580984b85c2c0b010280c0980b8581602d38040c0980b8fc160200818320980005c520b010040c0970005c2c0b18818320971585c2c0b0145802068
  | 8, 0, 8 => 0x5c7e0b010185e0970beb47e0b010040c098a385d3c0b010040c0985f85c2c0b010043409815c742e1605808020680b8581602030bc12a280b8a5560b010040c0980005c1602008193e0977d85c2c0b010040c0980b858164e010cc0c0980b8a4160200818124d81585c2c3f05808020680beb02c0b010040c0989e0ac2e1605808020680b85816020081b560980b8fc16020081954098
  | 8, 0, 9 => 0x1585c2c0b012d0020680005c2c0205018300971585d7a1605808020680b858160200868580985f85c2c0b298040c0980b82da80200818b20986c0ac2e1605808020680b8a42c0b01004760980005c7e0200818300971585c2cc205808020680005c2c0b42804500970b85804010306012a280b858160200868b20980bce42c020081830098003187e0b010040c0970005816020081858097
  | 8, 0, 10 => 0xb8593c0b010040c0981585c2cac05808020681585c160200818b20984605c2c0b010040c0981585c2c0b01004ea0680b85b5c0b010040c0980b85816020081812e780b8fc16028b0040c0980005c2c0b01005140970b02c0401030b1e20981585c2c0b00818320980b85816020081a540980b2ac160200818580980b8581602008196e0980b02c0401030b0124d80005c16020081936097
  | 8, 0, 11 => 0xb8581602030bcb20980b85816020081812f080b858080b010040c0980b8581602d98040c098d905c2c0b010040c0980b8581602638040c0988e85c7e0b010040c0985f85c2c0b010185e0980b8587e0b010280c0980b85817b1010040c0980b85816020081a44098d805c2c0b010040c0980b82c0401030a0b20986305c520b010040c0980b85b5e0b010040c0980b8a416020081882098
  | 8, 0, 12 => 0x5c2c0b0086832097000ac2e3f058080206763058160200818580980b858040103060b20980b02c04010310458098da85c2c0b010040c0981585c2c0b010040ca280baf47e0b010040c0980b8a42c0b01004340980b8581602030bc580980b85816020081b2a0981585e721605808020680b85817b4010040c0985f85c2c0200818300980b8581612010040c0980bdd42c0b0100460098
  | 8, 0, 13 => 0xdc05c2c0b010040c0980005c160200868b20970b858d20b0100434098db85c2c0b010040c0980b8fc1602009d40c0980b8581602008199a0980bc242c0b010040c0980b82c040103165920980b85817b6010040c0980b858164e0100434098000ac2e1605808140670b858160103260320980b858040103060580980bb58520b010040c0980baf42c0b010280c0980b8a416d4010040c098
  | 8, 0, 14 => 0xb859800b010040c0980b858160200818133480b8a4160200818500980b9a4980b010040c0981585c520b010040c0980b858160200da00c0980b859580b010280c0980baf42c0b01005300984b85c2c0b00818320980b02da80200818580980b82c05b900818b20980b8fd580b010040c0980b82c040103260b20980005c520b01004760970b8581602051d40c098000ac2ec20580802067
  | 8, 0, 15 => 0xb85816020501812a2815858160200818580980b85816020081b740980b8581602008195e0980ba642c0b010040c0980005d3c0b010040c0970b8581685010040c0980005c2c0b030bc3209715afc2e1605808020680b8fc16020081812a280b858161200818120580b82c040103064b20980b8a42c0b010185e0980bce47e0b010040c0984b85c160200818b20980b85816020086812058
  | 8, 1, 0 => 0x5c1602030bcb20970b858d20b010185e0980b8581602498040c0981585c2c0b010040c2c8de85c2c0b010040c0980005c080b010040c0974205c2c0b010040c0980005c2c0103064300970b858160238004340980b02c0401030a0580980b85b780b010040c098dd85c2c0b010040c0980005c7e0b010280c0970b858164e010185e0981585c2c0b010040c5980b8a42c020081830098
  | 8, 1, 1 => 0xb8581602030bc120580b85816010306413c180bf002c0b010040c0980bdd42c0b01004340980b8a4160200819300980b85816020081b7e0980b858171600818320980b02c0401030b012ff80005c040103060b20970005c2c0b0f0040c0970005c520b01004340970bef82c0b010040c0980baf42c6d010040c0980b8581602030bc127480b8589c0200818300980bad87e0b010040c098
  | 8, 1, 2 => 0x5f85c7e0b010040c0988e85c2c0b0081832098002fc2c0b298040c0970b85816020081813c480b858040103060120580b85816020081b860980b858160200819e20980b82c051600818b20980b85816026d804340980bc242c0b380040c0980b85816ca010040c0980b858d2de010040c0980b8587e0b00818320980bf082c0b010040c0980b858d20b428040c0980005c2c0b110040c097
  | 8, 1, 3 => 0xb858160103066c00988e85c160200818b20980b858160205018b20980005c2c0b01004280970b8592c0b010040c0980b8fc160200818b20980005d7a0b01005300970b8a4160200818320980005c2c0b05018500975f85c2c0b010280c0980b859fc0b010040c0980b02c04010326058098e305c2c0b010040c0980b85817c5010040c0984b85c520b010040c0980005816020086858097
  | 8, 1, 4 => 0x4b858160200818580980005c520b010185e0978e85c2c0b0136c0c098e405c2c0b010040c0980b858160200818132c80b858160205018580980b85804700081830098000ac2e16058040c1970b85b8e0b010040c0980b8a41c0b010040c0980baf42c0b00818320980b858164e00818124d80b8fc16020081858098a385c2c0b01004340980005d800b010040c0971585c52160580802068
  | 8, 1, 5 => 0xac2e0b010040c5971585c2c6905808020680005c520200818300974605c2c0b01004340980b85816013a818320980005c2c0b170040c097d10ac2e1605808020680bdd42c0b010185e0980005c1602008195e0970baf4160200818b2098e485c2c0b010040c0980b02c040103064580980b858160200b740c0980b858160200819660981585c2c0b27008020680b858d20b00818124d8
  | 8, 1, 6 => 0x581602030bc580970bf342c0b010040c0980b859bc0b01004340980b730160200818580980005c2c0b010c40c0970b85817cb010040c0980b8581602888040c0980005c2c0b01004600970b859580b00818320981585c2c0b010040c7485f85db40b010040c0980b85b2e0b010040c0986305c2c0b010040c0980bc40520b010040c0980b85817ca010040c0980b85b500b010040c098
  | 8, 1, 7 => 0xb858060b010040c0980b8a47e0b010040c0980bb582c0b010040c098a385c2c0b010185e0980bce42c0b00818320980b858160229804340980b85817ce010040c09800058040103060580970b859bc0b014580c0980bab0160200818b20981585c2c0b010040c0584605d620b010040c0980b85804db00818300980005c2c0b190040c0970b8a416028b0040c0980b82c04013a818b2098
  | 8, 1, 8 => 0x1585c2c0b011c0020688e85c2cde058080c0980b8fc164e010040c0980b02c051600818580980bc242c0b01004340980005c2c0b05018320970b858980b010040c098670ac2e1605808020688e85c520b010040c0980bf402c0b010040c0980005e120b380040c0970b8a42c0b010280c0980005c7e0b00818320978e05c520b010040c098e785c2c0b010040c0980b85816010306412a28
  | 8, 1, 9 => 0xb0fc160200818580980b8fc160200818127480b858160200819c60980baf4520b010040c0980005d2c0b010040c0970b8fcd20b010040c0984605c2c0b010185e0980bf482c0b010040c0980005c2c0b01004760974605c2cab05808020980b858164e010280c0980b82c04010316412a280bf442c0b010040c0980b859620b010040c0980bce4160200818b20985f85c2c0b011b80c098
  | 8, 1, 10 => 0xb8fc160200818120580005c160200819660970005c2c0b0110c0c0970005c2c0b01018800971585eea1605808020680b8fc16025a8040c0988e858160200818580980b85816020081813d480b858160205018127484605c2c020081830098000ac2e290580802067148581c0b010040c0980005c160205018b20970b858d20b010280c0981585c2c0b010040c0980b85816020081ba6098
  | 8, 1, 11 => 0xb858045300818300988005c2c0b010040c0985f85c2c0b0081832098000ac2c0b010040c2c70b85bac0b010040c0980b858168501004340980b85816020081812ff84b858160200818120580b8a5580b010040c0985e858160200818580981585c2c0b0136c020680b858160205018120580ba70160200818580987d8ac2e160580802068ea85c2c0b010040c0980b8a41602009d40c098
  | 8, 1, 12 => 0xbc242c0200818300980005c2c0b01004340970b8581601030645809815d1c2e1605808020685f85c160200818b20980b02c04013a818580980b8fc1602380040c0980b85816020081813d780005c2c0b120040c0974605c2c0b01004820980b02c0401030b2fe0984b85c2c0b010040c0580b858160103064b20980bc242c0b010185e0980ba902c0b010040c0980b82c04010316413998
  | 8, 1, 13 => 0xb02e7c02008185809815a302e1605808020680bdd47e0b010040c0980b858160200868124d80b858160200f680c0980b82c040103164580980bea47e0b010040c0980005c520b010280c0970b85816020081bb20980005c2c0b090040c0970bb64160200818120580b8581602dc8040c0980bf602c0b010040c0980b8a416020081812a280b2b0160200818580980bce4520b010040c098
  | 8, 1, 14 => 0xfc160200818580971585c2cde05808020680b8581685010185e0980b85816020081bb80980b02c0401030b012a280b8fc16026d8040c0989c858160200818580980b858160200818138184b85c2c0b010040c0980005d620b010040c0977c05c160200818b20980bdd42c0b010280c0981585c2c0b010040cd780bf6c2c0b010040c0980b8581602030685e0980005c980b010040c097
  | 8, 1, 15 => 0x4605c2c0b01004500984e058160200818580980beb42c0b010040c098a385c7e0b010040c0980b8a42c0b00818320980b85b980b010040c0980b0fc16020081812058da8ac2e1605808020680b8581c0b010040c0980005c2c0b270040c4d71585c2c0b0114c020680b8590a0200818300980b85816020081bba09800058160205018580970b8581602218040c098000a41c0b010040c097
  | 8, 2, 0 => 0x4605c7e0b010040c0980005d480b010040c0970bd48520b010040c0986305c2c0b01004340980b8a4160200818b20980bc402c0b010040c0980b858060200818120580b858164e00818320981585e121605808020680b85816020081bc00980b85a9e0b010040c0980b85816028b004127485f85c520b010040c0980b85816020081bbe0980b85816020081bbc098a385c2c0b010280c098
  | 8, 2, 1 => 0xb8581757010040c0980b9a4160200818b20980b8fdbc0b010040c0980b8107e0b010040c0985f858160200818580980b858040103060124d80b858160208818120580b82c9c0200818b20980be582c0b010040c0984605c2c0b010280c0980b858160103064127480b8a4160200818580980005c160103064b20970b858d20b00818320980b859560b010185e0980b858164e010041e098
  | 8, 2, 2 => 0xb82c04010326cb20984605c2c0b01005300981585c2c0b42808020688e05c2c0b010040c0980b8581716110040c0980b8fc1602298040c0980bf842c0b010040c0980b85816d401004340980b8587e0b010040c0980b8a42c0b010040ca280b858160103064120589e05c2c0b010040c0981585c2c0b010040c1a80b02c040103164580980b82c040103164127480b85816020081813c18
  | 8, 2, 3 => 0xb8581602031045e0980b8581602008000c0980b8581602009d4127486c05c2c0b010040c0980b85abc0b010040c0980b8a42c0b0106c0c0980b859840b010040c0980bc247e0b010040c0980b858160200800120580b8a416020f0040c0980b8581602ae0040c0980b85816020081812ae84605c2c45010040c0980b82c040103164120580b858160103067300980bf882c0b010040c098
  | 8, 2, 4 => 0xbb642c0b010040c09800270160200818580970b82c047000818b20980005c520b00818320976305c2c020081830098000fc160200818120570b02c059c00818580980005c1c0b010040c0970b02c040103588580981585c2c0b0100434098000ac2e1605808020670005c2c0b01004b60970bc242c0b010280c0980baf42c0b010040c0986305c2c0b010185e0980b85816020081ac0098
  | 8, 2, 5 => 0x25c2c0b010040c0570b8a4d20b010040c0988e85d800b010040c0980bc242c0b011a00c0984b85d2c0b010040c0980b8fc160200818340980b8a41602008193e0980b8a42c21010040c0981585c2cab05808020680bdd42c0b00818320981585c2c0b010040c4d8bd85c2c0b010040c0980b8581602009d40c0980b8a4164e010040c0980b858d20b012000c0980b859b40b010040c098
  | 8, 2, 6 => 0xb8581685010280c0980b858173e010040c0980b8581601030655a0980b85816850118c0c0980b859a802008183009800058160103064580970ba647e0b010040c0980bdd4160200818b20980b8fc1685010040c0980b85816db00818320981485816020081858098f205c2c0b010040c0980b8a416020081812748002302c0b01004820970b85816020086bc60980b85816020501834098
  | 8, 2, 7 => 0xb858160200818880984605c2c0b01458020980b02c0401030b0127480005c7e0b010040c0971585c2c0b010185e0980b85816020081813a680005c520b010040ca27a385c2c0b00818320980002c040103164580970b1a4160200818580980b85816020081812a280b858160200819cc0980b8a4160200818120580b82c04db00818b20988e85c2c0b170040c0980b02c9c020081858098
  | 8, 2, 8 => 0x5c520b0106c0c0970005d840b010040c0970b8fd560b010040c0980ba702c0b010040c0980b02c0401030b0120584605c2c0b00818320980b8a41602380040c0980bad82c0b010040c0980b8fc160200818124d80b8581602008181383815b182e1605808020684b85c2c0b120040c0981585c2c0b010040c418a385c160200818b20980b858160200818137981585c2c020081830098
  | 8, 2, 9 => 0x5db40b010040c0970005db20b010040c0970bdd4520b010040c0980b858160200818139980005c2c0b270280c0970b02c0401aa818580984605c160200818b20980b859bc0b0081832098000581c0b010040c0970b858160200868320980b85bce0b010040c0980b85bcc0b010040c0980b859560b010280c098f285c2c0b010040c0984b85c2c0b01004340980b858176f010040c098
  | 8, 2, 10 => 0xf505c2c0b010040c0980b8581602032605e0980b8a416026d8040c0980b85816020086bbc0984b85c2c25010040c0985f85c2c0b010040c0980bb78160200818b20980005c5221010040c0970b85817e9010040c0980005c2c0b010685e0970005c2c69058280c0970b8581602f40040c0980b02c047000818580981585c2c0b6a008020680b85ae40b010040c0980bca4520b010040c098
  | 8, 2, 11 => 0xb85816020081bd80986305c7e0b010040c0980b858160200818580980b8fc16020081882098ba858160200818580980bc242c0b00818320980bd482c0b010040c0980b82c045300818b20984605c2c0b01004ea0980b858160200818b20984b85c2c0b0112c0c0980005c2c0200868300970b8fc16020081966098000a416020081858097f585c2c0b010040c0980b85816020086bc0098
  | 8, 2, 12 => 0x4b85c2c0200818300980b858160200fb80c098f685c2c0b010040c098b285c2c0b010040c0980bce42c0b190040c0985f85c2c0b270040c0980b02c04db00818580980bc24160200818b20980bc282c0b010040c0981585c2c0b010040c2880b85816028b004340987c05c2c0b010040c098a385c520b010040c0986305c2c0b010280c0984b85c2c0b010185e0980b85816020501882098
  | 8, 2, 13 => 0x5f85c2c69058040c0980b85816850145802098
  | 9, 0, 0 => 0xb8581602298040c0980b859bc0b010040c0984605c2c0b010040c098a385c2c0b010040c09800058160200818580970b85816026d8040c0980bdd42c0b010040c0980005c520b010040c0970b8581602380040c0980b858160200818120580b858160200818127480005c160200818b20970b858d20b010040c0980b858164e010040c0980005c2c0b00818320970b8a42c0b010040c098
  | 9, 0, 1 => 0x5c2c0b010185e0970b858160200818320984b85c2c0b010040c0980b858160200819300980005c2c0b01004340970b858160200818500981585c2c0b010040c0980b85816d4010040c0986305c2c0b010040c0980b858160200818820980b859560b010040c0980b858160200818124d80005c2c0b010040c0970b8581685010040c0980b858160200818340980bc242c0b010040c098
  | 9, 0, 2 => 0xb858160200818580980b858160200818b20985f85c2c0b010040c0980005c2c0b010280c0970005c7e0b010040c0970b85816020081812a280bce42c0b010040c0980b859580b010040c0980b8581602009d40c098000ac2e1605808020670baf42c0b010040c0988e85c2c0b010040c0980b8587e0b010040c0980b85816028b0040c0980005c2c020081830097
  | 10, 0, 0 => 0x5c2c0b010040c097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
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
  | 0, 0 => 0xe0f80707c03c000000000000000007398039cc1c7333333566db378000000000000000000000000001ffffffffffffff0000000000000ff0007f80000007fff800fff83e707c0383e01e003fc03f87f03fcc701f0380f80fc1e1e1e33c71ed601ce600e73071ccccccd59b6cde
  | 0, 1 => 0xe730073980006600660cc066900000000001fffc000000000000000000000000001f801f83c01ec6000000000078000000000000000ff0007f80000007fff800fff83e000000000000003c003c07803d8fffffffffff00000000000000001fe000ff00000000000000000000
  | 0, 2 => 0x3ffffffffff0000007ffffc00001fffc0000007fffe0000000000000001f999f83f6defe01c0000e000000cccccc19b6cde000000000000007800780f007b1f07c0383e01e003fc03f87f03fcc701f0380f80fc1e1e1e33c71ed600000000000000f000f01e00f63
  | 0, 3 => 0xe0f80707c03c007f80000fe07f8707c0383e01e0000000007f03e03ffffe00000f0000000003ffff0001ce600e73071ccc00cc19b6cd21c07c0e03e03f00000000f1c7807f8c67fc633e38cccccca9924c847c1fe3e0ff0ffe01fe03c07e01801fff00fffffff0000ffe000f83
  | 0, 4 => 0xffffffffffc0007ffffffffffff807398039cc1c73ffffffe6db3fffc001fe0000001fffe000000001c1f00e0f807800ff00fe0000000ff0007f80000006666000fff82e007000038000003f003f07e03fcffc001fe00000000000003ffe00001ce600e73071c0000000000000
  | 0, 5 => 0xe3f83f1fc1fc0f87878730e384a00000000001e003fc03f87803d8f8fe0fc7f07f03e000000038e101ffffffffff80000000001ffffff00000000003ffffffffffffffff80700000000000333300066db373fffffffffffffe0000003ffff0001c0000e000000cc00cc1980cd2
  | 0, 6 => 0xe7300739838e6666000cdb66e0ff0647f832038f30cf32e627348701f0380f80fc00000000000001fe000ff0000000ffff001fff07c1c07c0e03e00007800780f007b1f07c0000001e003c003c07f03f8c7c1fe3e0ff0fffe1ffe3fc7fede01ce600000071ccccc0019b6cdc
  | 0, 7 => 0x3fff80000000000007ffffc000000003ffffff80001fc000000000000000000003c01e01fe319ff18cf8e3ffffffe64937f00e7300739838e0000000cdb640007398039cc000330033066db3780000000000f000000000000000001ce600e73071ccccccd59b6c80
  | 0, 8 => 0xff18cff8c67fff99ff99f33f9968f83fc7c1fe1fffffffff80fc1fc00000000000001fffe00336c0b9ffffffffff8000cc00cc1980cd21c07c0e03e03fe7e7e7eef1c7b5807398039cdfffc00000066db20000000000000e3999999a8000001c1f00e0f8078000f000e01c0090
  | 0, 9 => 0xfffffffffffffffffffff0000007ffffffffffe003fc03f87f03fcf83e01c1f0000000000000000001fff000000078000000001ffff801c07c0e03e03f0787878c0000000f83fc7c1ffe003fc03f800fc03000000000000001999800336c0b9fff00fff8078000000001ffff80
  | 0, 10 => 0x7e007e0fc07f9800000000001c73f333f57edbdfc701f0380f80ff9e1e1e33c71ed7c1f00e0f807fff0000001fc0f8000000000003c007f807f00000007f8c67fc6321c733333351924c87fc001fe0000001fffffffffe0fffe000ff0000000ff00001fff070
  | 0, 11 => 0xe730073980006666660cdb66f000000000000003fffc00000000003ffe01ffffffe0000000001f01c1f00e0f807800f000f01fc0fe300e7300739838e666666a0000007ffffc000000003ffffffffffe0000001fffff0001ffffffc0000fe380f81c07c07e0f000f01e38f63
  | 0, 12 => 0x1c07c0e03e03f0787878cf1c780707c007c1ffe00003fc07ff03e3000001ffffffffe00000000000fe01ce600e7378e3333332a649321000700003803807860788f187b5f07c0383e01e003ffffffff03ffffc001fe0000001fffe003ffe001fffffffffff8000000001ffff80
  | 0, 13 => 0x3c007fffff0000000000000000001f83c3c3c67803d8ffc0000000000019998003ffe0b9fe319ff18cf8e3000000064930000000000003c007800780f007b1800000000000003fffffffffffffffe01fff00f001fffffc3fffffe380f80000007e0f000f01e38f63
  | 0, 14 => 0xe0f80707c03c000000000fe07f9f07c0383e01e0033003307f03f4bffffffffff0e3999999ab36d9bc01ce600e730000000000000000000e7300739838e6060608cdb665000000000000003c003c07803d8c701f0380f80fc1e1e0003c71ed1c1f000000078000000001fc0f80
  | 0, 15 => 0xff0007f80000007878000fff8340003ffffffe1fffffffff80001fc0000000000fffffe01fc0000001c1f00e0f807800ff00fe1fc0f80000000000000007ffff80fdb7bf80000000001ffff3333350000000701f0380f80fc18181823c71e95fe000ff00000000000001fff07c
  | 1, 0 => 0x3f07800780f007b1807398039cc0003300330000000383fcdc1fe6fe39ff99febfedffffffffffffffffffffffffffffffe0f80707c003ff807f80f01f8060f83fc7c1fe1ffc00000000fc003fc00000000f0000000003ffe000380001c0000000f0f0f01e38f6b
  | 1, 1 => 0x6666660cdb02e0000000000000000000007fffffc701f0380f80fc1fffffffc71efe01ce600e737ffffffffff9b6cde00e730073980000000000cc0640000000000001c7333333566d817383e01c1f00fffffe01fc3f81fe6000000000078000000000000000
  | 1, 2 => 0xfffffffffffffffffffff0000007ffffc00001fffc0000000000000039cdfe3190e38666665736d94200000fffffffff0000001ffff8000000000003c007f807f0000000000000000001c7333300066d8170039cc01ce6ffff99999ab36d9bc0000000000071c0000000000000
  | 1, 3 => 0x7ffffff00003fff800000001fffc0000007ffc003ffffffffff00000000003ffff01ffffffffffffff0000001ffffffffffffffffc0007ffffff00003f8e03e0701f01fffc3ffc7f8e3dac039cc01ce6ffff99999ab36d9bc01ce600000071c00000019b6c80
  | 1, 4 => 0xe03e00007ffffff0000358e03e0701f01f83c3c3c67fffffffc001fe000fffe0000003ffe001fffff00e737fff0000001ffff801c07c0e03e03f00000000f1c7b5fffffc000000000000000000000000000000000001ffffffc00000000000000007fffffffffe00007f
  | 1, 5 => 0x7ffffff000000707c0383e0000000000000000000001cc000e60e38019802806c019ffffffffff8000ffff001fff07cffe737ff39838e7fffe6afffe7f000000000001c700000000000003fffffffffffffe0000003f81f01fe300ff18078003333320649321
  | 1, 6 => 0x3ff807f80f01f806707c0383e01fffffc03f87f03fcc0000000000f000000000000000000000000007800ff00fe1fc0ff3ffffffffffc0007ffffffffffff807398039cc1c73ffffffe6db378039cc00000fffe000000336d901c1f00e0f807800ffffffffc0ff3
  | 1, 7 => 0xe0f80707c03fffffffffffe07f9807398039cc1c73ffff3566db37bffffe01ce6ffff99999abffffbdc1f00e0f807fff0000000000000fffffff83e3fff8000000ffffc07fffffffffffffc00000066db203ffffe00000000000000000000003e0ff1f07f87ff00ff01e000000
  | 1, 8 => 0xfffff800003c000000000fe07c07ffffc00001ffffffffffffffe0003ffffffff0001ffffffc001ffe00000000007fff0000000000000e0ff3000003fff8000000ffb7c000000000001fffc0000007fffe03ffffe01ffffffe0000003ffff06380f8000007fff0000001e38f00
  | 1, 9 => 0x7ffffff000000707c0383e01ffffffffffffffffc7c0323e01901c60066014012001ffffffffff871c0000000000000000000000003f0787878cf1c7b5f07c03fffffe003ffffffff03ffc00001c1f000001fe01fc00000e600000000007fffffff000000000
  | 1, 10 => 0x38e666666acdb66f7ffffffffffffffc3c3c67ffffaf8fe0fc1f00f03e1e001c038e121f9ff8fcffc7fe0fff0ff9ff8ffb0000000000038e666666acdb66f0f83fc7c1fe1f83c3c3c678e3dac000003e0ff0001ffffffc0000fe00000ff0000000ffffffe00007c
  | 1, 11 => 0xe3f83f1fc1fc0007800700e00487f83e3fc1f01f83ffffc67fffdfc00000000000fc1e1e1e3000000000000000000000cccc0019b605cffffffffffc3f0787878cf1c7b5f07c0000001fffc0000007f03e03ffffe00000fffe0000003ffff0001ce600e737ffffffffffffffff
  | 1, 12 => 0xfffff8e03e00000000000000000000000000001c733333350000003fc001fe000f1c66666654c92041fffffe0f807fff0000001ffff80000007f8c64000199999500001080739bffffe0003ffffff80001fc0000000000fffe0000000000001c1fe6e0ff300000000000000000
  | 1, 13 => 0xfffff8f83fffff8000000ffffc60f83fc7c1fe1ffc03fc0780fc030039cc01ce60e3999999ab36d9bdc7f01e3f80f803ff03fe3fc1ff3ffe73000003fff8000000fffe407fffffffffe0003ffffffffffffc7c1fe380f80ffe01e003007e011c1f00000007fff0000001ffff80
  | 1, 14 => 0x1c07c000003fff8000000ffffc000000000001e38cccccca9924c87ffffe00000fffe000000336d901fff00000007fff0000001ffff801c07c0f83fc3f0787ff8ff1c7b7807398039cdfffc0000000000003ffffe0000000000000003ffff01fffff00e7300000000000000000
  | 1, 15 => 0xffffffffffc000000000000000000000000001e003fffff80000003ffffe00000fffe0000003f81f0001fff00fffffff0000ffe000f8300000000003ffffffffffffffffff8c67fc633e38cccccca9924c8400001fffff0001ffffffc0000fe00000fffffffffffffffe00007f
  | 2, 0 => 0xffffc000003ff00000000ffffc000000000001fffc0000007fffe0000000000000fc1e001e03c01ec601c00000007fff0000001980c80ffe7f0000003fe0000000ffffc07ffffc00001fffc0000007fffe00701f0380f80fc1fffffffc71ed7c1f00000007fffffffffffc0f80
  | 2, 1 => 0xe0f807ffffc0007ffffff00003f8f83fc701f01fffc3c3c678ffdafffffe01ce6fffe0000003ffff01fffff000007fff0000001e38f00fffff8f83fffff8000000ffffc07fffff83e01fffc0000007fffe03fffffc1f00fffffe01fc3ffffe7fe000000007fff0000001ffff80
  | 2, 2 => 0x7ffffc0007ffffff00003f8e73f8739fc1ff3f3f3f77efbffc739fc39cfe00000000000000001fffffff18cffff0000001ffff8000e730073983fe7ffffeecdb66f0f83e47c1f21f8fc3cfc6f8e7daffffffffffff0000000003f81f01ffffffffffffffff00fe1fffff3
  | 2, 3 => 0x3c007f807f0fe07f9f1fc1f8fe0fe003fc03f87f1ffdc701f0380f8fffffffffffc71ed7fffffffffffffffffffffffff801ce7f000003fff8000000fdf7c0007398039cc1c7000000066db378039cc01ce60fff99ff9bf36d9bc000000000007fcfcfcfdc000000
  | 2, 4 => 0xe3f83fffffc0007ffffff0e387f80739800001fffc0000007fffe0003ffe01ce6fffe00019a8001f04380f81c07c07e0f0f0f19e38f6be0f80707c03c007f807f0fe07f98000000000000000000007ffffffffffe00000fffe0000003ffe001fe000ff18c8000ffff32bfff07d
  | 2, 5 => 0xffffff07c03fff8000000fffff9800003ffe000003fffff800001fc00001c1f000001ffffffc0000e7fffffff000000000000000000001c07c0e03e03f07ffff8cf1c7b58000007c1fe000003fc078000033ffffffffffffff99999abffffbc01ce600fff871cccccfff9b6cdf
  | 2, 6 => 0xe3f83f1fc1fc0181818110e384a00000000001ffffc3c3c60000000039cc01ce600000000000000001fe000ff00000000000000000000ffffffffffffff8000000fff8007ffffc701f1fffc0000007fffe03fffffc7f07fffe0000003ffff28380f81c07c7ffff0f0f19e38f6b
  | 2, 7 => 0x1c07f0e03f83fe787e78ef1f7b7fffffffffffe003fc03f87fffffffc633fe3190001fffe003ffe6fbfffff000007ffffffffffffffff000000073980007ffffff00002f7f8003fc001fffffffc007ffc1f3ffffe380f8ffffe1e1e33ffffd60000000000071ccccc0019b605c
  | 2, 8 => 0xff0007f8003fffffffffffff83e7f8003fc0000003fffffffffc1f0701f0380f80ff9e1e1e33c71ed7fffff00e737fff0000001ffffde00e7300739bfff80007ff0006417f8c67fc6320003fffc007ffc1f0039fe01cff0fff99999bf36d9bc380f81c07c07ff00ff01e038008
  | 2, 9 => 0xff0007f8003c007fffff0fff83e00000000001fffc000000000000000001fffff0001ffffffffffffe01ce600e7307fcfcfcfdd9b6cdefffff800003fff8000000ffffff800000000000003fffc007ffc1f3f3ff000000fffe0000003ff1f003e0ff1f07f8000000000003f00c
  | 2, 10 => 0xe0ff3707f9bc007f807f0fe07f9ffffffffe01fffc0000007fffe03ffffffffff0e3999999abfffffe01ce600e73000000000019b6cdefff807ffc0000000000000000007fffffffffffffffffc007fffff0701f0380f80ff9f9f9fbbf7dffffffe6000007f1c0000001ffff80
  | 2, 11 => 0x7f8c640007ffffff00003ffffffffffffe003fffff87fffffc00000000000001e001e03c01ec7fffffffffff800ff00fe00000001f07f8f83fc3f0787878cf1ffb7ffffff83fcdfffc0000007fffe0383e0dc1f06f0381e181c838c128380f81c07c07fcfcfcfdde38f6b
  | 2, 12 => 0x7398000666666a00002f7f8c67fc63200000000001924c84039cc00000fffffffffff36d901ffffffffffffff0000001ffffffff18cff8c67c001980190320190ffffffffffe00000000007ffffffffffe000fffffe000003fffff003e0ff0000007ff000000003f000
  | 2, 13 => 0xffffff07c03c007f807f0fe07f98e03f8701fc1ff003f00700f8033fc001fe0000001fffe003fffffe0000000000071cfcccfd5e00f63ffffffffffffff8000000ffffc07fffffffffffffc00000078e3c00701f0380f80fffe1ffe3fc7fede01ce6fffff871cfffffff9b6cff
  | 2, 14 => 0xe03e0000787878cf007b5fffffc739fdfffc0000007fffe03ffffffe000fffffffe003fffff9fe0f8ff07c00000000000000000e0f80707c03c007f807f0fffffffffc03fc001e003fffc007fffff3fc633fe319f1c6666665400000000000000007800f000f01e00f63
  | 2, 15 => 0xe0f80707c000000000000fe07f9fffffc00001ffffffffff8000000039cc01ce60e3999999abffffffc7f07e3f83f81f0f0f0e6000000000007ffffffffffffffffffffffffffffc001fffc0000007fffe00701f0380f800000000000000001fe0f8000007fff0000001ffff00
  | 3, 0 => 0x7ffffc0007ffffff000000007ffc03ffffffc0003ff80000007c1fffffff0001ffffffc07e0ffc7f07e3f83f81f0f0f0e61c7094ffffff07c000000000000000000007398039cc1fff33ff37e6ff378000000000000000000000000001fffffff18cffff0000001ffffa1
  | 3, 1 => 0x1c07c0e03e00007800780f1c7b58e03e0701f1fffc00000078e3c03fc633fffff0001ffffffcc926ffc1f00e0f807800fffffe1fc0ff31c07f8e03fc3fff87878ff1c7b580739800001fffc000000000000383e0000000fffe0000000000001c7f00e3f8078000f0f0e01c7094
  | 3, 2 => 0x3f07ffff8c00000000000000001ffffffffff800000000001fffff000000000000000fe000ff0007f87ff000001e000000ff18cff8003c7199998003249907fffffffffe0003ffffff800000003ffe01fff0e3999999ab36dfbfc1f00e0f80781f0f0f0e61c0090
  | 3, 3 => 0xffffc7fffe3ff07fffffcfffffffffffc000001f8000000078e3c0000001c7f0700001e1e1cc000029ffffffffff87e0f0f0f19ffffff00e7300739bf8e7fe67facdb66f707c038fe0fe003fc3ff9ff03fdc00001fffff00000000000000000000000000007ff00ff01e000000
  | 3, 4 => 0xfffff8e03e03f0787878cf1c7b5ff8c67fc63200000000000000003fc1f1fe0f800000000000000001c1f00e0f807f1cffccff5fc0ff3fffffff83e3ffffffff8cffffff8e03e0701f1ffffffffffffffffc739fc39cfeffffffffffff7dffe39cfe1c07c07fcf0f0f19fbefeb
  | 3, 5 => 0xfff807ffc000007fff800fff83e7ff3fbff9fc1ff3fffff77fffffffc001fe000fffffffe003ffe0f9fffffffe737fffffffcd5fffffee3f83f1fc1c00000000000e384a7fffffffffe1ff3f3f3f77efbffc701f0380f8ffffe1e1e33c71ed7fe000fffff8000ffffffffff07f
  | 3, 6 => 0xffffffffffffffffffffffff83e7e7ffbf3ffdfff3fff3ff7ffbffffc001fe000fffffffffffffffffffffffffffff1cffccff5ff6fff1ce7f0000003fe0000000fdf7c07f83e3fc1f1ffffffffffffffdffffffe0000000000000003ffe001fff00fff807ffffffffffffffff
  | 3, 7 => 0x7ffc00000007ff000001fffffc00001fffffc03f87fffe03ffffe380f8fffffffffffffffd7fffffff0000000ffff001fff07cfffff80739bffffffffffffffef00000000001e07c3c3c39871c250701f1fffff0fc1fffffffc71effffffffffffffffffffffffc0ff3
  | 3, 8 => 0xffffffffffc38e7fffe6afffe7f007398039cdffffffffff80000000000000000fe39ff99fe800000039cfe1ce7f0000000000000000000f83807c1fc0f80000730000407ffffff3ff1ffffffc3fe7ffffec7c1fe3e0ff0000000000000000000000000007fffcccccd4000000
  | 3, 9 => 0xfffffffffffffffffffffcdb66f707f9b83e01fc73fc03f87fdbfcc0000000000ffffe1e1e30000001ffffffffff8000ffff001fffffffffffffffffff07ff87fcffc7fdf07f9800001fc700000007fdbe03ff9cdffce6ffffffffffffff9fdc1fe6e0ff37ffffffffffff6fff
  | 3, 10 => 0xfff807ffc0000000000000000007fffffffffe1f83ffffc67fffdffffffffe000ffffffffffffffff9c1fe6e0ff30000000000000000000fff807ffc00000000000007c1fffffc00001ffff3333357fffe000000000000fffffe01fc0000001fffffe0ff37fffffccff5ffffff
  | 3, 11 => 0xfffff80000038e0000000cdb6407f8c6400001e38c0000001924c038c603c6301f006060604408200000000000007fff0000ffe000f83fffff807003fffe600660ffffe9707f9b83fcc1c7333333566db37bffffffffff0e3999999a8000001ffffffff807ffffffffe1ffffff
  | 3, 12 => 0xff07c0000003f00000000ffff807fff9bfffcdfc73fffffd7fffffc0380001c00fffffffffff3019a5f9ff8fcffc7ffffffffffff8ffbe0180700c03c00198019032019080000000001fffffffc000000003ffffe39cfefffff9f9fbbfffffe000000000078e3333332a000000
  | 3, 13 => 0x7ffffc039cc1c7333333566db37bfffffffffffffffffffffc71ed7ffffffffff871c00000019b6c80e0f80707c03ffffffffff0000007fffff83e01fffffffffffffffcf83fcc01ce6fe3999999abfedfbc39cfe1ce7f07e0f0f0f19e38f6b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f94747ca3c927f807f0fe07f992f398979cc3c7333333566db37a4a52b252958925555557c000001fffffffffffffffffffffffffffffd6bffeb5f36dffffd5ffff83e747ca3a3e51e493fc03f87f03fcd70bf0b85f82fc1e1e1e33c71ed76fef7b7f7bcf9eeeeeeff9b6cde
  | 0, 1 => 0x25e7312f39868a664466acd266f494a564a52bffffffffffab6d60122a50915283249f801f83d01fc7252959294affffffffffeadb580ff4217fa109124ffff800fff83e2414a120a504483c003c07803d8fffffffffff8925555557ea494fffe842ff4212249ffff001fff07c
  | 0, 2 => 0x9294ac94a57ffffffffff56dac07ffffc00001fffd5555507fffe01b7ad4dbd6a3659f999f83f6dffe4bc6225e310b0ccccccc19b6cde48a942454a0c927e007e0f407f1fd7ef7ebf7bf6dbfeabffff03fcf7affbbd7fdafe5f5f5f7fc71ed7b57bddabded5b2faaafbfe00f63
  | 0, 3 => 0xe8f94747ca3c927f807f0fe07f9f47ca3a3e51e493fc03f87f03fcfffffe00000fffeaaaaa83ffff004bce625e730f1ccccccd59b6cde5c2fc2e17e0bf0787878cf1c7b5ed0c6768633c38cccccca9924c845c1ae2e0d70db601fe03c07e018017bd00bdeddb60000ffe000f83
  | 0, 4 => 0x6d6b536b5a80000000000a9253f92f398979cc3c7333333566db37bfd085fe8424493fffe003ffe0f9d1f28e8f947924ff00fe1fc0ff3ff4217fa109124ffff800fff83e3474a1a3a506493f003f07e03fcffd085fe8424493fffe003ffe0f84bce625e730f1ccccccd59b6cde
  | 0, 5 => 0xa3d03d1e81f40f87878730e384a645ca322e51e493fc03f87b03f8e8f40f47a07d03e1e1e1cc38e128dad6a6d6b500000000001524a7f00000000001db6aaaaaa056dac012f188950842c3333311066db373ffffffffffffffffffffffffffe41c2020e100904cc00cc1980cd2
  | 0, 6 => 0x25e7312f39878e666666acdb66f1970c4cb862271f30cf32e62734970bf0b85f82fc1e1e1e33c71ed7ffad7ff42166dbffff001fff07c5c2fc2e17e0ad0785078cf107b5f47ca120a51e493d403d07f03f8d7cbfebe5ff2ff7e1ffe3fc7fede4bce6254210f1ccccc4419b6cdc
  | 0, 7 => 0x9294a800003fffaaaaaa056dac07ffffc000011248000000549280120a50905282241e001e03c01ec7b4319da18cf0e3333332a64932125e7312f39878e666666acdb66f12f188978c42413300330669337a4a40000000f6daaaaaa815b6b004bce625e730f1ccccccd59b6cde
  | 0, 8 => 0xda18ced0c6797599bb99532d9908b835c5c1ae1b6c03fc0780fc032dd0856e8424493fffe0037fe0b9ffffffffffcd96eeaaeffda4eff5cafe2e57f0ffe7e7e7eef5d7f5dbfbdedfdefffffffffffefff77802108010841e3999999a912490141a00a0d0068040f000e01c0090
  | 0, 9 => 0x6d6b536b5a9db6aaaaaa0ffffffffffffffffff6dbfeabffff93fffa3e51d1f2880015401542a014e7fff6a000007b6d5555541ffff805c2fc2e17e0bf0787878cf1c7b5c2c90a16485e493fc03f82b91632dd0856e8424493fffe0037fe0b9fff6afffb57b6dfffffe1ffffff
  | 0, 10 => 0x482942414a0c927a007a0f407f1b6f7b9b7bdc7cf3f333f57edbffd72bf8b95fc3ff9f9f9fbbd75fd7f5fbdfafdeffffffffffffdbff380900404803c927f807f05602c0244631223183c733333353249a87fd085fe8424493fffe003ffe0f9fe842ff4212249ffff001fff07c
  | 0, 11 => 0x25e7312f39878e666666acdb66f494a564a52b9b6ffffeafab6c00002f7a017bdbb6c0001ffc001f07d1f28e8f947924ff00fe1fc0ff325e7312f39878e666666acdb66f36b5aa4a52a0002aaaaafd49280000001fffff0001555557c0000feb85f85c2fc17e0f0f0f19e38f6b
  | 0, 12 => 0x5c2fc2e17e0bf0787878cf1c7b5f47ca05c1afe49156a957ff03e324a52adad6afffeaaaaa815b6bfe4bce625e733471999999536d95e4c2f42617a0b907860788f187b5f47ca3a3e51e493fc03f87f03fcffd085fe8424493fffe003ffe0f9fffffffffffffffffffffffffff
  | 0, 13 => 0x9294ac94a57ffffffffff56dac02c16e160b705f83c3c3c67863d8ffd0844a8424493bbba003ffe0b9b4319da18cf0e3333332a649321c8b94645ca3c927f807f0f607f18000000000000000000000000003ffed5fff6af6dbfffffc3fffffeb85f84829417e0f050f01e38f63
  | 0, 14 => 0xe8f943434a3c922a802a0fe07f9f47ca3a3e51e493fc03f87f03fcfffffffffff9f3ddddddffb6ddfe4bce625e730410888889512485e25e7312f39878e666666acdb66f2454a120a506493d003d07a03f8d70bf0b85f82fc1e1e1e33c71ed7d1f280000079245500541fc0f80
  | 0, 15 => 0xff4217fa109124ffff800fff83e000257ffffe124aaaaaaf80001fe4a52b25295ffffffffffd5b6b01d1f28e8f947924ff00fe1fc0ff3ff6b57fb5a99b4fffff80ffffbfc94a564a52bffffffffffab6d60170bf0b85f82fc1e1e1e33c71ed7fe8426d42122495555001fff07c
  | 1, 0 => 0x582dc2c16e0bf0787878cf0c7b192f398979cc3453322335669337bb7fdddbfeefe79ff99febfedffedad6a6d6b53b6d5555541ffffffe8f94747ca2124d52ad50a8dd398b835c5c1ae1b6c03fc0780fc033ff48400000f6daaaaaa83ffeb00b85685c2b41360f0f0f01e38f6b
  | 1, 1 => 0x25c2112e1085866666660cdb26e494a564a52b124aaaaaaf800000170bf0b85f82fc1e1e1e33c71ed76fef7b7f7bfffffffffffbffdde25e7312f39868a664466acd266f12e3189718c3c7333333566d9373ebf7bf5fbdffffffffffffb7fe701200809007924ff00fe0ac0580
  | 1, 2 => 0xffffffffffffffffffffffffffffffffc00001fffd5555507fffe00979cdb43191e38cccccd736d94200000fffffbb6dffffffeadb5ff9294ac94a57edb7fd57ff5602c012e3189718c3c7333333566d9372dfdef6fef7fffffffffff7ffbbc01084008420f1ccccccd4892480
  | 1, 3 => 0x7feb5c00001fffd5555507ffd601b5ad4dad6a00000000002a494fffffff6d6b57fff5555541ffffffffffffffffe249555555fa9253faf17f578bfa5fefc3ffc7f8efdaedfdee4bce6ffffbbbbbab7ffbbc4bce6000000f1c44444419b6c80
  | 1, 4 => 0x6f5ff4000555555f000035ae17e170bf05f83c3c3c678e3dafff5afffad7fffffffffffffebf9fffff25e737fffdddddd5ffffde5c2fc2615a0bf02828280f1c7b5fffffc00001124800000054928024a52b252958925555557c000001252959294affffffffffeadb580
  | 1, 5 => 0x494a54000555555f0000007d7ef7ebf7b124aaaaaafd4029cc1418c0a0c60c30019802806c019ffffffffffe6dbffffabffffa7fffe737ff3997aeffffe6afffe7f004210000003c711111102249203fffffffffffffffffffffffffffb4308da18470613333320649321
  | 1, 6 => 0x124802a80000d8007d7ef7a3e51fffffd57f87f6ffce0240000000f248aa00a81580b00000000000039245500540ac05806d6b57ffffc000555555fa9253f92f39adfdee3c73bbbbbfe6db37adfdee00000fffeaaaaa837ffb01d1f28fafdef924ffaaffffc0ff3
  | 1, 7 => 0xfafdefd7ef7fffffffffffedff9dbfbdedfdefbf7fffffbfefff37bffffe4bce6ffffbbbbbabffffbdf5fbde8f947fffff55fe1fdbff3fffffffb7ebffffffffacfffffffffffffffffffffffffffffffffffffff252958925555557ea494002e0d71706b86db00ff01e03f00c
  | 1, 8 => 0xfffff800003edb2a802a0ff27c07ffffe4a52bffffffffffffffe0000a51fffff0001555557c0014ff25295809007fffff55fe0adb580fffff800003fffaaaaaa0ffffc000000000000edb55555502b6d603ffffe00528fffeaaaaa83ffff07bd7fd000007fff5555541efbf80
  | 1, 9 => 0x747ca3a3e51edb7fd57f87f6ffcc480222401101860066014012001ffffffffffcf9eeeeeeffdb6eff482942414a09b07828780f0c7b1f47ca3fffffe493feabffff03ffc00001d1f28000154015400000e7252959294affffffffffeadb580
  | 1, 10 => 0x58622222204492407ffffffffffffffffffffffffffe8f40f41a00d03e1e0a1c038e121f9ff8fcffc7fe4fff0ff9ff8ffb2542112a1085866666220cdb26e2f97fd7cbfe5fcbc3ebc7f8f3dbc000002e0d70000015403c00001800000ffd6b8000aaaaabe00007c
  | 1, 11 => 0xa3d03d1e81f40b07850730e204a7fb7ebfdbf4dfa7ffffc67fffdfe4a52b25295afe5f5f5f7d430a016e842254212249dddd001bff05cffffffffffebf97d7d7dff9e7bffd7ef400001fffd5555507f6fe03fffff25295fffffffffffffff004bce625e733f7ddddddd5bffdde
  | 1, 12 => 0xfffffae17e2249505050ca92535c94a564a52b3e7bbbbbbfa24920368423b4211e1c66666654c92241ffffffafdeffffffffffffffff3000006d0c64000111111500001092f39bffffe1042aaaaafc4921fc000000000076daaaaaa815b6b01ffffffffffc492aaaaabf524a7f
  | 1, 13 => 0xfffff82810bfffaaaaaa0ffffc602810814084092401540000fc032dfdee4bce69f3d99999ab36d9bdd5f29eaf94f927ff03fe3fc1ff3fff7b800003fffaaaaaa0fffec07ffffffffff124aaaaaafd4929fc5c1ae280d00db601ea03007e011d1f28000007b6d5555541fdbf80
  | 1, 14 => 0x5c2fc000001ff6aaaaaa0f7dfc000000000000c1844444400924403ffffe00000fffeaaaaa83ffff01fffff000007fff5555541ffff805c2fc2f97fcbf0787d78ff1c7b7dbfbdc979cdffff7777756fff779b5ad40000000000000002a49401fffff25e7344928888895524a5e
  | 1, 15 => 0x6d6b536b5a80000000000a9253fc948024a401edb7fffff82b6d603ffffe00000fffeaaaaa83ffff00005280029419240000540000f839294ac94a57ffffffffff56dac024042120210c1844444401924c8400000dad6a000000000000000ff25295fffffffffffffffeadb5ff
  | 2, 0 => 0xffffd000003ff6aaaaaa0ffffc0494a5400001fffd5555502b6d60160b70905282fc1e0a1e03c31ec765eb5000007fff5555541bdbd80ffeff000001ffeaaaaaa0ffffc036b5a800000edb55555507fffe0170bf1bd7fd2fc1f5f5f7fc71ed7f5fbd9294affffffffffffdbf80
  | 2, 1 => 0xe8f947ffffe000555555fa8053faf97fd70bf05fefc3d7c678ffdaffffff6fef7fffffffffffffffbdfffff000007fff5555541ffff80fffff8b835ffffaaffaafffffc67fffffa3e51fffffd57f87ffffcffffffd1f28fffffeabfc3ffffe7fe842000003b6d5555541fff580
  | 2, 2 => 0x9294afffffe249555555f00003fbef7f9f7bfc7ff3f3f3f77efbfffffffffffff8925555557ea494fffffffda18cffff777776bffffa1b7e7b5bf3d9ffefffffeedffeef2f17e578bf25f8fc3cfc6f8e7daffffffffffffb6dff55ffffc9ffffffffffffffffffffffffffffff
  | 2, 3 => 0x482942414a1c927a807a0f607f1f4fcaba7e55e493fc03f87f13fdf7affbbd7fdfffffffffffdf7fd7ffffffffffffffffffffffffffffffff800003fffaaaaaa0ffffc012f398958c43c7111111066db378df9ee6fcf71fbf99ff9bf37f9bc210941084a1ffcfcfcfdca9a580
  | 2, 4 => 0x214017ffffc000555555f08203f92f39800000fdf55555506fff60002f7a014a4bb6c0001ba8001f05bd7fd5c2fc57f2f0f0f19e38f6bfafdef47ca3edb7f807f0fe07f98000000000000000000000000003ffffe00000fffeaaaaa83ffff01fe842ff5ada249ffff22bfff07d
  | 2, 5 => 0xfffffb434a3fffaaaaaa0fffff9800003ffed40002aaaaa800001fc00001f5fbd0001555557c0000e7fffffff4214492aaaa001524a7cdebfeef5ff7bfdfffffdff7dfb58000005c1ae000002a8078000033ffffffffffffffffffffffffffe4bce625fff8f1ccccceff9b6cdf
  | 2, 6 => 0xa3501d1a80f00181818110a280a494a564a52bffffffffffab6d602dfdef6fef78925555557e2490bdffad7ffd6bc492aaaaabf52407cfffffffffffffffffffffffffffffffff7affbfffffffffffffffafffffe42802fffeaaaaa83ffff29bd7fddebfefffffffffffefbfeb
  | 2, 7 => 0x5d2ff2e97f8bfc787e78ef1f7b7f6fdabb7ed5e493fc03f87f93ffffd295fe94a4493fffe003ffe4fbfffff000007fff5555541ffff80000005bfbdc000555555f00002f7feb5fff5affffffffffffffd7f3ffffeb85f8ffffebebeb3ffffd64b8c6254210f1ccccc4419b64dc
  | 2, 8 => 0xffd6bffeb5ffffffffffffffafe7fa10bff5ae8927fffeaffffc1f172bf8b85f83ff9e9e9eb3d75fd7fffff256317fff5555541ffffde00b5a805ad6edb00007ff0006c17fad6ffd6b78b2ffffc8afffc9f4979ee4bcf71f3d99999bf36d9bc2c0d51606a86db00ff01e03b008
  | 2, 9 => 0xffd217fe90bdb6ffffff0fffafe494a5402109ffff7777752b6d60000001fffff0001555557c0000ff6fef7b7f7bdffefefefffbbeddefffff800003fffaaaaaa0ffffc012a1089508489277774006ffc173fbffa00000fffeaaaaa83ff7f000a042050210000000000002400c
  | 2, 10 => 0xedff776ffbbe9a7fc47faff27ffffffffffed5fffffffff87fffffdb7bdcdbdee1e3999999abb6ddfe4ac62256310000000000112485effffffffffe249555555fa9253ffffffffffffffffffffffffffffd70bf0b85f83fd9e9e9eb3d75fd7fffee000007f7d5555541ffff80
  | 2, 11 => 0x6d0c640001111115000010fffffffffffffffffffffffffffd60b70b05b82b41e141e33c01ec7fffffffffffdb6ffaaffffe4fff5d2fd2e97e8bf0787878cf1e7b7ffffffb7fddffffff77fd7fffffe8740d43a06d0381e181c838c129bd7fddebfedffefefefffebafeb
  | 2, 12 => 0x12f398000444444a00002f2404212021000000000001000886dfdef25295fffffffffff7ffb01fffffffffffffffffffffffffffda18ced0c678511991195320190fffffffffff124aaaaaafd4929ffffffe00095fffeaaaaabfffff002e0d70000006db005500003f000
  | 2, 13 => 0xffffff47ca3edb7f807f0ff27f98a8358541ac1b6003f00700f8033fd085fe8424493fffe003ffe0f8915ac48ad61f3cfcccfd5e92fe3fffffb6b5abfffaaaaaa0fffffffffffffffffffffffffffffffffd70bf0b85f82fd3e1ebe33c77ed64bce6fffff8f1ceeeeeff9b6cff
  | 2, 14 => 0x482942e17e0890785078cf007b5fffffdf7bfdfffff7f7f77ffffffffffffe842fffffffea83fffff9ffffffffffc492aaaaabf524a7fe8f94747ca3c927f807f0fe07f9fffdabfd085edb7fffd507fffff368633b4319e1c66666654c9264391728482947924f500f41ec0fe3
  | 2, 15 => 0x686943434a00000000000a80539fffffe4a52bffffffffffffffe00979cc4bce61e3999999ab36d9bd47a07a3d03e81f0f0f0e61c7094000007ffffddb6fffffff56daffffffffff5afffffffffffffffff37affbbd7fd8925555557e8414d7fffff000007fff5555541ffff80
  | 3, 0 => 0x7ffffc000555555f00003f805ef402f7b76d80003ff8003e0c14085fffff0001555557c0480fe4280221401280d05050401c7094ffffff47ca22495500550a9253992f398979cc3d7733773566ff37a4a52a0000089240000000000001fffff480847fff5555541ffffa1
  | 3, 1 => 0x4c2b42615a08907800780f107b5ef5ff77affbfffffffffffbeffad20211fffff0001555557c8004fff5fbdfafdeffffffffffffdbff35c2feae17f4bf9787878ff1c7b5dbfbdc00001fffd5555506fff603ebf7a00000fffeaaaaa83fb7f0147a02a3d01680d0f0f0e01c7094
  | 3, 2 => 0x92048490241bf4fffff8c56da8000000000000edb55555502b6d60000000dad6a000000000000000fe000950004a8492000001e000000da18ced000387199998803249907ffffffffff124aaaaaafd4929fc97bdc4bdee1e3999999ab36ddbf45a05a2d02e81f0f0f0e61c3090
  | 3, 3 => 0xffffd7fffebff6ffffffcfffffffffffc000015fc94141407cf3c000000147a070000141414c000028fadfa7d6fd17e0f0f0f19f3cf7fa5f7352fb9bf9e7fe67fadfb6ef747ca3afe5fe493fc2bf9ff03fdc00001fffff0001555557c0000fe240951204a86db00ff01e01b000
  | 3, 4 => 0xfffffae17e2bf9787878cf9e7b5ed0c6768633020888888a9000887fdbf5fedfa09015555432a494ffd1face8fd67f3cffccff5fd2ff3fffffffb7ebffffffffacffffffae17e170bf0ffb7d7d7d67beffafffffffffffffffffffffffffffefbdfe5c2fc1ffcf4f4f59fbefeb
  | 3, 5 => 0xfffb57ffdab124ffffd50fffd3ffff7fbffbfcfff7fffff77ffffffff5affe842fffffffea83ffebf9fffffffe737fffffffdd5fffffe2140110a008000000000008200a7ffffffffff7ffbfbfbfffefbfff7affab85f8ffffebebeb3df7fd7fe842fffffa249ffffabffff07f
  | 3, 6 => 0xffffffffffffffffffffffffffffefffbf7ffdfff3fff3ff7ffbffffd085fe84276dbfffea83ffebf9ffffffffffffbeffeefffff6fff7deff000000ffe2a2a2a0fdf7c07fffffffffffffffffffffffffffffffe00000cdb6aaaa003fff401fffffffffffffffffffffffffff
  | 3, 7 => 0x5ef4000000055f000001fffffe02401fffffd57f87fffe03fffffbd7fdfffffffffffffffd7fffffff42166dbffff001fffa7cfffffdbfbdfffffffffffffffef00000000000a034141410030c20170bf1fffff2fc1f5f5f7fc71efffffffffffffffffffffffffffff
  | 3, 8 => 0xfffffffffff7effffff7fffff7fdbfbdedfdefffffffffffefff77a0250901284fe79ff99fe95a4b00fbdfe7deff0490a8a8a9d524a7f0090280481640b00000730000407ffffff3ff1ffffffd7fe7ffffec5c1ae2e0d70924015403c04801925295008427fffdddddd4adb580
  | 3, 9 => 0xffffffffffffffffffffffffffff6ffbba3e51fcf3fd13f87fdbfce4a52a20090ffffebebeb15b6b01fed6aff6b52249ffff001fffa7ffffffffffffffb7ffd7ffffe7fff6ffb800001fcf15511507fdbe03ffdefffef7ffffffffffffffbfdfffffffffffffffffffffffffff
  | 3, 10 => 0xfffb57ffdaa0005555550a9253ffffffffffffdfefffffefffffdfffffffffad7ffffffffffffffff9dbfeeedff74410aa88ab5524a7f002940014a00000000000000501fffffc02109ffff7777757fffe024a52b01200fffffeabfc15b6b01fffffedff77fffffddff5ffffff
  | 3, 11 => 0xfffff8000027cf2222220edb7406d0c6400001c38c4444401924c020840304201c0060606044082000000000000019240000540000580fffff907083fffeeaaee0ffffe976ffbbb7fdd3c73bb33bd76dbbffffffffffff9f3ddddddffb6ddffffffffffb57ffffffffe1ffffff
  | 3, 12 => 0xff6fd000001bf4aaaaa80ffff807fffbbfffddfdf7fffffd7fffffecbd6b65eb5fffffffffff7b7ba5fdffdfeffefffffffffffffbffbc8184640c238101980190320190c94a5648001fffffffd502b6d603ffffefbdfefffffbfbfbbffffff2421192108f0e3333332a249100
  | 3, 13 => 0x7ffffc979cd3e7b33333576dbb7bfffffffffffffffffffffffffffffffffffffcf9eeeeeeffdb6efffafdefd7ef7fffffffffffedff9ffffffebf7bfffffffffffffffcfb7fdc4bce6fe79bb99babfedfbcfbdfe7deff17f0f8f8f9df3cf7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 495 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 495 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 495 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 495 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 56
  | 7 => 534
  | 8 => 472
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9358fbfa8f553795
  | 6, 0 => 0xfe025af9f8858e2cf498f1e9ed5c2245eb2fbd69e6702e34e65775f3e63533e2dff742ead95b81f5d15f9b6cd12c5fbfcff83b19c9d5e9b1c77327a9c0b9e7f5c0383de8bc866bf1bb54d6dbb9847a62b9697b8fb5ee44f0b38def9cb0e348fdaafebef9aa42ef71a3e754ff99f9834b99e0cb0a98e0c721945e62e09445aa9f85c497c98311e5a97e2b3fa8696f94b1646c9e145e8e8cdf5a552d2850506ad34f790ad24e702c8b4def006f4c720bde4444989d3705ebdb34ca268132b1c2e832889e0117e7eb6e12bd83560eebc1070a1a6e2307a7c6c906d5b2ce01785586
  | 7, 0 => 0x1f714bb31e2164a41cf51ab41cbc460c1cb72b1e1c8014c21a88e08b199b89461931313f19011df918fa936918c949bb16d9da461677a176165ad6cc14ea121414b6dbab14a2713212f79db51266300812373fbc12344f22122445001164664f1090d4930fb0fb1e0f3ad1d20f1bbb400eb4685e0de4d43d0d8242e70d69f8b30c63f5740c51f0e90bddc30e09c352630990f8f609380fd4091783d608c240fe0894833f0891d3ec080ed28007c4f17b07abb53c076b652007682a9a06cc0a22068f37df06702c4b05adbcb604f27c6e04bc78390469870f043de6fa04308058039d8bc802d6b5970285c8da01dfc60500fcbcf600e3454100c98b4100164c95
  | 7, 1 => 0x3926d0fb390fc9263806f51937235dc336fff84636e9b4de35182b3f34fe19b3349c32e33406302834001f3133b1eab833a2557d338d7ef4338ca33332f7a62632f2976932607e9c321b92e7316806b730fdb59830e893b330c1874830be6335308c6c3030166e862fd2bb572f8b44352f2ce4cc2df7d7e62db8c1c32d8fa4172d3c4e342c6d3d172bb7946e2b67e2f42b2ee6b12a9d141729d8b8d129689b0728a985ec287f38ec284b8a6b283886fe27c6d074278bc274274327e3270442b3259602d123f4142323d66c01239816802372d72e231c17d72300a58a22ee679722e324e62277646120e5525020d44a152095c482208cfc252086e9f02014f6c6
  | 7, 2 => 0x5fe8db155fb94ce95e7aba4b5dd4e3c05dcf6f935d2738d75c64ed535c5f392f5c09abb45bc1c96e5baf4fea5b9340275b5bdba75a1e2c7e59b50b9857b394f057105f8756f6b93456b3e7e0568fd3a2554d3e5652d7e4e852a7a7ac51b27c0b50a72b414f9572af4f29e0d14eed048a4e8ac4104e04851c4e003b964db453214d7367df4cc975b84cafc42b4c7b214e4c3be6884b9d19a84a1e2fb049f3b1cf4992040048d1af4746401453461ee800449cab7f4458916443c02be143ab3743431f5d60421dfd194211d02241c9edef416478b34128b8583edaabed3ea6761b3e3916a43e06d4c33d6d90453d1524cf3c0ba7ee3bdd40a6399b3f9c395d73d2
  | 7, 3 => 0x800429dd7f1aac2e7f16c98d7ed72b9e7ec54ab97e36f1407db1d5e47d87add67cfa965e7b92d5907b4e07a07b338a227a7436d37819365977545ac1771b1afa76abe47e76547652753cd87c73ed845973b93c3b7296ed8c7261ed7970c409cc70a538f37056a4bf705096566fea429c6df22b9e6dc9ac696cfbcd216cf2dada6c6df3a36bc734426af397156adda5f86ac05b686a7398016a5d6d8d69c052b06889e07368810486687d50a4679e922066dbb4016623482a6613f98e65a3f96a65a0717364e7d4c564e4a61b647e4f746431919863e0daa363b18318639ff5ea62d1bbfe62ccf2c4628ff35b6261d50e61c4ca09612d86946105ed1760fd27c8
  | 7, 4 => 0x9eeddbd39ee8402f9ecddde99ec525f09e57715f9dede79d9dbfc3e49d693aad9d2587949d24de869cb6c4159b69b2ca9932bd7e98ede31198b85969979656a2973c9ebe9729037a97033c9d96952d76956f33f794a40e8993da54a1928f37499181ceca9113a2ba90ab7929906cc8fd9008a20c8ff1716e8eebe2598eac1c1c8df3f5888deb1aab8da84cb88da15e9c8d6196138d4c72af8ac96ee18a89fb078a6c67b389da4aa789a81592890870db88db1f0e87e64047868e90528611ea85857a9b8084606b24846045eb84554d6184408b868422344c83d55b4e83bda70983b5fb2483af9dc38395fa1282bdd06b82af60f18159c9f0809a223980761e00
  | 7, 5 => 0xbace1b3bba1b9cc9ba188cf6b9eb58bbb9724ec9b94fde4eb894ad2bb7ae08a2b7a1f54db78e6097b777c4cfb73af671b6c1a914b659775cb6225a98b5582c3eb4c678f3b47d6c8bb398956eb1bad7c1b17be717b1575fe5b12b8a76b0f7444bb07fffe4aff6235baf30a67baf1e1cf4ae5f719fae532b4aae42d19aadc0bf04ad74ef34ac9d4b7eac52b293ac2ff7d2ac013418ab8d39dcaacff15eaaab4b85aa7b3ef3aa1d5a1ca9fd05ada8dfa593a85aec82a84c7657a7ac2d15a7a34756a6f4aca9a6971700a5fc59b5a5b70c88a488fc3ea454e127a355d875a330ef54a22fb625a20951b7a16d9a7da13bc272a11191f49f4d37e79f3a78fd9f347fa6
  | 7, 6 => 0xdaeafa2fdae8fa02da7d8061d9ec8cf9d9a3840dd8c55910d8c49050d8c02ba6d7da1c62d7b78622d70629ebd69fc53ad633f60ad5675ff3d4c4beb8d29feb48d24bcde8d23c6553d2218c4dd1b12bfdd0d7160dd02833bad008803ecf1008b0ceb9b6ddcead0bbdce143b7dcdd53e1bcd679067cd3d5fe9ccf611f9cc623daecc478247cbedf5bbcbd7efceca9d12e7ca5f237fc952a32ec861f688c7a66a66c61e73d1c5c6048cc5c05a0ac56497b8c506b13dc473b8cdc45af3f8c3db220fc3a53f24c33a5035c1ef4465c19c7855c16ce0f6c13a6001c11c134cc047c27ec03691f8bf9eb5febf0d9875be31eb63bd9f2fcabd816734bd57b953bae5d9d9
  | 7, 7 => 0xf48dc47df487882ef47d578cf3e928d1f24d3e18f17ea517f14b696af0ffa727f0c94cbff08555aff0144d17ef3c85c6eefdf988eeefc172ee9f484bee1c3b25ee0f2c2aece089b5ec296628eb693e5beb4488d2eb1bcae4eab87239ea86bbddea7e5a58ea724ce4ea04f79ae9061e23e8bdf12de8b96856e7f7dd42e7923154e69c1567e4cb9d88e485ba91e4002b32e3d9d697e36c142be2e25028e2bd3d99e2989782e2409462e1d906c6e1693461e13cfe9de0f8803fe0e30f86e0ded9ece0574793e045310ae02ea024e01c9ac7df5e8ecfdedfcd84dec127e9debad3e1de6f68a2dda7b50cdd375138dca64ce1dca41f50dbef145fdb57c61adb126aab
  | 7, 8 => 0xffa51c9efe955fedfe2600bafcef2995fbdf11d5fb7b65c8fb619c8bfb48ea22fb3a3182faa06856fa7ade33f9fde3c6f979884bf94511dbf926833ff905cab7f85763bff71cb87af71c100cf6b7773af4a87c20f494a606
  | 8, 0 => 0x2651bd6224ebbc0223d66c01237cdf752337f35b22a83ace227957f7209f67771f233dd11e7b260f1dedaf2f1d6cc1251c4f9d401b5837d81b23c1681aea0a4d1a8a871e1a0a90471795e897166637bb165c071915d593211526407d13753dcd13741cbf12859ef01203cd3d11f56dd811f2fca41148f4dd10fb98ac10bf01891082a12f0f3fa5900e0815b50dd52f760dcb36fc0d82bce40c0d30c80bfe0a830a944c7d0a39349c0a1fa6d609d68ccf098434f4089092cb0833f08107db97c8068a02260650719205dedabf0542e9eb053879fc04f8aa7204d926380449746d03b7b65302dc474402364b0c0177affb011ae94c0102193100fde39700e490f2
  | 8, 1 => 0x455186bb4518904744fac76444bce07c43ce3f714328eb0143007ac442d3728c4273a13c41a5e6104127055140fbaa5140e84f8e40c7e707404bf1993ff68f7c3f2081f13ef803273eeef4383e95daab3d5b38783d4653de3d421e443cecc7523c82caf53c7335f03c5a87423c1a0eb13b7a38d33a93fdb63a5d6d8d3958a0f338e13390375cae673739210536c21e2336b8da2f367490733665029135758c3a353ad8eb343d60ba31e4c1ee31cd2cc231caa44b315793512f2d3de32efa42272eaf12402e5ad0f42e4d59812dc2dfc42dbc729b2d8fa4172d85324f2b6edaf12af013f42a92cbe4298a64c92946da2728e43b1e28c93b4a281f543527b71d74
  | 8, 2 => 0x6dd35ccc6ce1db266c6fb5386bdfc9916aa6156169a020e96992b6f7697fbbe5687be4eb686b79bd67fd978d670c27f96673a3f365a9e554658d4dec6589e6d0653f8376650d018564fe0ced640b0b2163e0daa362e4a82462df2e2262c0d36d623d59bb615fcb71611f4c9560e283725f9c88fb5f42f66a5df314645d9313835ccd19515c2d31435b642e405ab1743c5a659f51586cdc5d5843cc1457071c3856f6dacc56be7b5a55eec6f455ca6f1f54faa4b6547a381d536d36bc53064a7252d9dbb35288adbf5259d3f65169f3c250a5f51e4fb656414f8c4ec84f47666b4d654bd94d1f0d0a4999d4f84942a334475dbbe84732c7a14719203d46710d20
  | 8, 3 => 0x8cf9d90f8cbc55858c564a1f8b313f378a5c00318a59084f89b41fc0887fc31787eccaff86ca8c4985e9baae8552cf17847d64f584515c6283a2a3aa82bdd06b81a96b4a81825f16817d0fd480f867437fe33ba27fd0a08c7f3218677eb1fcf27e7070f57e66cd0b7e29b6107df89e587d7af2fe7c5139427be224367be06ce07b9511f57b34b1e67a7d51517a73dcc57a72d595789c2ad677eaa228775fe21d7715c2df76f5200b76aedd4d769239d8762e800a75c248c775835276757c98e9757993917506df3b748f851c744b2fc673f5bfea73ce2ab6723112c2716e180b709f29e0709007b36ffad12e6fe334a96fdeeb236efb5b9c6e9f6f316def1460
  | 8, 4 => 0xae42d19aae04ca34adb40031ad59fbe6ad2b887fad236b49ad0ecbffacd12ef0ac905a35ac03c689ab8d39dcab8343f3aae93829aa179779a9dcb0daa87d0737a81cf1a1a7d6ccb2a7b45779a787170ba69ea38aa477a994a4219285a31aba40a1f93924a0d911b6a02f27be9f665d639ea809f79e6b37349e3da5289ddc40279db428559d99e6009c2db8489b53d3019b2729919a6fb15599e605dd99a889eb988a940b980b9786971576b396d0746a96bfd52d95cf9faa95beaa3695a5e40294354ce093ed392e92e93b1e92e0a5cc92b76c1d92251e769222e770920fb90a90e558af90c4429e90bdf7528ebfc4d98e6174548e2c693f8dbb17a38d705020
  | 8, 5 => 0xd220727dd12c9509d0a04b2ccf539ec1cf2bfc21cd2c68a3cd087d4bccaea0ebcbf8a2e1caea6e3dc99f71c2c8feaf3ec89dcc01c88e04d1c7ca2bc0c7b2b977c6961c3bc665ab70c5d12534c5bd75a7c56e85b2c4fea445c401c7bcc3c94e1ec397ce49c28895cfc2838668c188a4c0c0b1d38bbffa6377bf6c4192bf203be4bf043721beaa9bedbe46a967be3cff8dbe33af47be137c31bd43e831bc61b383bc493651bba1d803bb73ec4ebb5aa7dabaf6b536bac7e909b97c442db94a71c2b91526ddb8c5c946b8acea46b873dd03b777c4cfb6b87180b5f3d32ab398956eb36f1e86b359fd8cb2f317fab2840b19b1c03c6db07786a3b02a5e0aaec60e88
  | 8, 6 => 0xf3481209f26ad793f2355aabf1585dc2f11ca230f110d2ecf0cb414af0ca0198f0c1a738f08bbb4af023cf4befced22eef3c85c6ee40ed3bed4cb68ced407379eb6e52dfeb693e5bea6b2033ea52f08fe98d012ee98519f3e90c618ae7f270b6e7919837e7484ecae682d354e5b9d19ce5b3348ae48b24f7e39c45fae2b31bb3e2699555e2409462e1daa23be1b418c1e1693461e04b7191e02ff8c6dff6d8e6dfdc66f4df752a01df632782ddcd7784dd4e61d9dcdb46dbdcae7700db22e5a3db1f1e4fda3bba91d9ce1a0cd9915874d8a178c2d8a058a1d85ec19bd7202886d6416443d5a17579d56e1b5dd54d50f2d4950c5cd3360f72d2ef6187d2cc32a8
  | 8, 7 => 0xff4ee851ff1600c5fea82cddfe2600bafdcbb131fdae81a5fc481500fbdf11d5fbb07c3ffb8c9ad2fad91c3efa8ae9a3fa15893bf98822def9305a69f7f9260df6ba45b7f6b1a46cf65cc7a3f65a6128f586699ef50052a3f4d53b27f3b5d1ab
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa1797793f2081f13d421e44343d60ba31caa44b2eaf124015d5932112859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x401000000040100
  | 6, 0 => 0x460d520200460d5201002108020200460d5201003608520100460d520100460d5201003608520100210c820200460d520200460d52010000000000006008520100460d520200460d52020060085201000004010000620d5202006005520100620d52020000040100006005520100620d5202003608520100460d520100460d520100210c8202000004010000620d520200460d520100460d52020060055201
  | 6, 1 => 0x460d5202000004010400000401040000040104000000000300460d52010036085201006008520100460d5201003208420200460d520100460d52020000000003000000000300460d5201000004010000460d52010000000003000000000300460d520200000401009c1650030200000401040060085201
  | 7, 0 => 0x61010000040104000000000300000841020000012101000000000400000000000000000004000000e102000000000300000000040000040100000010c1020000000003006005520100000d51010000006102000000000100000000040000000004000000000400460d520200000851010000000001000000a102000000000100000000030000055101000000000300000c410100000d5101
  | 7, 1 => 0x210100000d51020000016101000000610100000000030000000003000000000300000000030000000003000000a1020000000003000000000300000000010000000004000000e101000000000100000c4101000000000000000000040000000004000000e10100000000040000000003000000000200000000030000012101000000000400000c41010000000003000000000400000000000000000003
  | 7, 2 => 0x10000000000000000000400000401010000000003000000000000000000010000000003000000e10100000000010000000002000000000200000d5101000000000300000121020000002101000000000300000000030000000001000000000400000000030000000003000010c10100000061010000000001000000e101000000000400000161020000000003000000000000000000020000016102
  | 7, 3 => 0x4000000000000000d51010000000003000000000400000000040000084102000000000100000c8102000010c1020000104101000010c102000000a102000000210100000000020000000004000010c1020000000001000000000300620d5202000000000100000121010000016102000001210200000000020000000001000010c10100000000030000006102000000210100000000040000000002
  | 7, 4 => 0x551010000000000000000e101000000000300000c410100000161010000000002000000a1010000085101000001610200000c410100000000030000000004000000a101000000000100000841020000000003000000000400000401010000000004000000000300000121010000080102000000000200000d5101000000000100000121020000000003000000000300000000020000104101000000e102
  | 7, 5 => 0xa1020000016101000010c1010000084102000000000400000000040000055101000010c10200000061010000016101000010c10200000000030000000000000001610100000000040000000001000000000000460d5202000000000300460d52010000100102000000000100000d5101000000000100000851010000000000000000000100000d5102000000a1010000000003000004010400460d5201
  | 7, 6 => 0x300000000030000002101002008420200000000000000000001000000e10200600852010000000004000000000300000401040000000003000000000100000000000000000003000000e10200000000030000002101000000e10200000000030026041202000000000100000d510100000000010000000000000000000400001001020000000000000000e10100000c410100001001020000000004
  | 7, 7 => 0x210100000000030000000001000000000400000401010000000003000010c102000000000300000000010000000002000000a10100000d510200000d5102000004010100000d51010000000000000000610100000841020000000002000010c101000010c101000010c1010000000001000000000400460d520100460d52010000000003000000000100000000030000000003000010c1010000000002
  | 7, 8 => 0x300000000030000000004000000e1020000000004000010010200000c0102000010c10100000000040000000003000000000400000000030000000002000000a10200000000000000104101000000000200000401010000000004000001210200000000010000000004000000000300000000000000000001000010c102000001210200000000010000000003000000a10100000000020000012101
  | 7, 9 => 0xe1010000000004000000610100000000040000000003000000a10100000000020000000004000000000300460d520100000000010000000003000000610100000000020000000001000000210200000000010000000003000000000400000000030000000004000000000100000000030000000003000010410100000161010000000003000000e1010016500202000000a10100000000010000000004
  | 7, 10 => 0x40104000000e10200000121020000016101000000000100000000020000000003000000000300000000010000006102000010c10100460d520200000000030000000001000010410100000c810200000c0102000000000300000d51010000016101000000e1010000000003000000000200000d51020000000001000000000300000000020000002101000000000400460d520100000401010036085201
  | 7, 11 => 0x16102000000000100000d5101000000000400460d52020000040101000010c1010000002101000000a1010000000002000000000200000000040000084102000000000200460d52020000000003000000000200000d51010000000001000000000400000021010000000003000000000300000000020000000003000010c10200000c410100000121010000000002000000000400000000010000002102
  | 7, 12 => 0x30000000003000010c1010000104101000000000400000000030000002102000004010000000121010000080102000000000200000000030000080102000000000100000000000000040100000010c1010000012101000000a1020000000004000000000300000000030000000001000000610200000000040000000004000010c10100000000040000012101000000000300000000030000000001
  | 7, 13 => 0x400000061020000000002000001610200000d510200000841020000000002000000000300460d520100000000010000000004000010c102000000610100460d52020000000003000000000400460d520200620d520200000c410100000c0102000004010100000061010000000003000000000300000000040000040104000000a101000000000200000161010000016102000000000400210c8202
  | 7, 14 => 0x200000061010000012102000000000300000161010000000004000000000300460d520100000000040000000001000000000300000000010000000003000000000000460d520100460d520200000d5101000010c101000001210100000161010000000001000000000300000000030000000004000000000300000161010000000003000000000300000d5102000000e10100000000020000000004
  | 7, 15 => 0x16102000004010400000000030000002102000010c10100000d510100000d5102000000e1010000002101000010c1010000085101000000000200000000030000084102000000000200000000020000000003000005510100000000030000000001000000610100000000010000000001000000e101000008510100000151020000104101000000000000000000000000000003000004010100000d5101
  | 7, 16 => 0x4000008510100000000010000000004000000000200000000030000055101000000000400000c8102000001210100000c8102000000000400000000030000104101000010c1020000000003000001210200001041010000000004000010c10100000021020000012101
  | 8, 0 => 0x3000000000100000000030000000001000000000100000000030000000001000001210100000000010000002101000001210200000000030000085101000000000100000000010000000003000000a1010000055101000000000300000000020000000004000000000100000000010000000001000000000300000d510100000000010000000002000001210100000d510100000d51020000000002
  | 8, 1 => 0x10c101000000000400000000010000000001000000000100000000030000000003000000a10100000000020000000003000000000300000000020000016101000000000300000000030000000002000000000000000c410100000000010000000004000000000300000000020000000001000000000400000161010000000002000000000300000000010000000002000000000100000000020000000001
  | 8, 2 => 0x21010000000004000000000100000000020000002101000000000400000161010000000004000000000400000000010000000000000000000400000000020000000002000010c10100000000010000000002000000000300000021010000000001000000000400000000020000000001000000000200000000030000000002000000000400000000030000000002000000000300000000040000000001
  | 8, 3 => 0x30000000001000000000300000000040000000001000000000100000000020000000001000000210200000000010000000001000000000300000000010000000004000000000100000000020000000001000000000400001041010000000003000000000300000000010000000002000000000100000000020000000001000000000100000000020000000003000000000300000000030000000002
  | 8, 4 => 0x200000000010000006101000000000200000000020000000004000000e1010000000001000000000200000000010000000004000000000100000061020000000002000000000200000021020000000002000000610100000000020000000003000000000400000021020000000001000000a1010000000002000000a1010000000004000010c1010000000003000000000100000061010000000001
  | 8, 5 => 0xd51010000000002000000000300000021020000000002000000e10200000000030000000004000000000400000000030000000003000000000000000000040000000002000000610200000000020000000002000001610100000000040000000001000000000100000161010000000000000000000400000061020000000002000000e10100000000040000000002000000000300000000030000000004
  | 8, 6 => 0x4000000e1010000000001000000000200000021020000016101000010c101000000000200000d5102000001210100000d510100000000010000100102000010c101000000000200000000030000006101000000000200000000040000000001000000000100000000040000000003000000210100000000010000000002000000000400000000030000000004000000210200000161020000000001
  | 8, 7 => 0x610200000801020000000004000000000200000000040000000002000004010100000161020000000003000000000400000000010000000004000000000400000000040000084102000000000100000000020000006102000010c102000000e1010000000001000001210100000161020000000001000010c1010000006102000000000200000000040000000001000000210100000161020000000000
  | 8, 8 => 0xc01020000016101000000000100000000040000016102000000000200000121010000000003000000000300000161020000000003000000000200000000020000000001000000000200000000010000084102000000000100000000010000000001000000a10100000000020000000004000010c102000008410200000d51010000000001000010c1020000000004000000000100000000010000000003
  | 8, 9 => 0x1000010c102000000a102000000000100000000040000000004000008410200000000030000000003000000000000000000020000000002000010c1020000000001000000e101000001610100000000010000000000000000e1010000000003000001610200000000010000006101000000000400000061010000000003000000000200000000030000000001000000000300000000000000000003
  | 8, 10 => 0x30000000004000000a10200000000020000000003000000000100000d51010000000002000000000300000841020000000002000010c101000000a1020000000002000010c102000000000300000000020000000004000004110200000000030000000002000000000200000000030000000001000000e1020000000002000000000100000000000000000004000010c10100000841020000000004
  | 8, 11 => 0x12102000000000100000000030000000004000000000000000151020000000001000000000300000000010000000003000010c10200000d51020000000001000001210100000000030000000001000000000400000121010000000003000000000300000000010000000001000000e10200000000030000012102000000000100000000040000000001000000e102000000000300000d51010000000004
  | 8, 12 => 0xe101000000000100000000030000000002000000000100000000040000000002000000e10200000000020000000002000001210200000000010000000001000000e1020000006101000000a1010000000000000000a102000000000400000d5102000000000200000000020000000001000000a10200000d51020000000001000001210100000000020000000003000000000300000021020000000001
  | 8, 13 => 0x100000d51020000000001000000000000000000010000000004000000000300000000010000000001000000000400000021010000000003000000000200000c8102000000e1010000000001000000e10200000000010000000004000000000400000000020000000000000000000200000000030000006101000000210100000000010000000000000000a102000000a10200000000020000012102
  | 8, 14 => 0x10000000003000001210200000000010000000001000000a10100000000030000000002000000000100000121020000000001000000000100000000010000000001000000000200000d5101000000000200000000000000000001000000000200000d5102000000000100000000040000000001
  | 9, 0 => 0x1000000000100000000010000000001000000000100000000010000000002000000000100000000020000000002000000000200000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1148 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1136 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1148 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 722 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 722 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366914363015598640615245035339776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102894__k11_aux

theorem PEqualNP.Outside.V_meta_102894__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914363015598640615245035339776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914363015598640615245035339776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102894__k11_aux.upper, PEqualNP.Outside.V_meta_102894__k11_aux.lower⟩
