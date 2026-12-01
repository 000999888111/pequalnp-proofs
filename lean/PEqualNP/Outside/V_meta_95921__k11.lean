import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95921__k11_aux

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

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x577f577f577f577f7f7f7f7f7f7f7f7f577f577f577f577f7f7f7f7f7f7f7f7f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x77777770f7f7f7f077777770f7f7f7f077777770f7f7f7f077777770f7f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x37f577f037f577f0f7f7f7f0f7f7f7f037f577f037f577f0f7f7f7f0f7f7f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x57775777577f577f777777777f7f7f7f57775777577f577f777777777f7f7f7f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x3377777733ff77ff77777777ffffffff3377777733ff77ff77777777ffffffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x3775777037f577f077777770f7f7f7f03775777037f577f077777770f7f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_79
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (75, 11), (15, 13), (77, 13), (15, 14), (71, 67), (75, 67), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78)]
def r1sG : List Nat := [7, 7, 7, 15, 75, 15, 77, 15, 71, 75, 71, 77, 71, 75, 77, 75, 77, 79]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 13, 14, 67, 67, 69, 69, 70, 73, 73, 74, 76, 78]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [87202046608131]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4c7728d3374e381
  | 4, 0 => 0xfe011435f88885d0aa0a9225645f6950422eb6f63277b20a134a31790d277c83
  | 5, 0 => 0xfe011435d1c6adb9a90d60ae8d990af88a462a2888207c935fd304c12c6743a3
  | 6, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000ccccaaaa000000000000aaaa0f0f0000000000000f0fa0a0000000000000a0a0ff000000000000000000f0f0000000000000f0f088880000000000008888aa000000000000000000
  | 0, 1 => 0x3333000000000000333300ff00000000000000ff55550000000000005555ff00000000000000ff00aa00000000000000aa00ffff000000000000000000ff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x41332103
  | 4, 0, 0 => 0x2763427c3427604b4194261342a1948276476534
  | 5, 0, 0 => 0x27634b26195276a95b27695b26e95b27c95276d95276935
  | 6, 0, 0 => 0xb27695
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xadeffffff288435deffa9435defadeffea50
  | 0, 1 => 0x148400541c0000fabe3eaf8ffd4015af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa4e746f7b38c640c62f80031ce600c646000
  | 0, 1 => 0x16c6207c1f9084f83e06078ffc001fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 7 := S_79.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (7, 6), (15, 11), (43, 11), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (23, 19), (51, 19), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (29, 25), (30, 26), (31, 27), (59, 27), (35, 33), (35, 34), (39, 37), (39, 38), (43, 41), (43, 42), (60, 44), (47, 45), (61, 45), (47, 46), (62, 46), (51, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [7, 35, 7, 7, 15, 43, 28, 15, 29, 15, 30, 23, 51, 28, 23, 29, 23, 30, 28, 29, 30, 31, 59, 35, 35, 39, 39, 43, 43, 60, 47, 61, 47, 62, 51, 51, 60, 55, 61, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [3, 3, 5, 6, 11, 11, 12, 13, 13, 14, 14, 19, 19, 20, 21, 21, 22, 22, 24, 25, 26, 27, 27, 33, 34, 37, 38, 41, 42, 44, 45, 45, 46, 46, 49, 50, 52, 53, 53, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4aa398bc
  | 5, 0 => 0xf61e82b4be1564d1
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000ff00ff00ff00ff00ffffffff00000000ff000000ff000000f0f0f0f0f0f0f0f08888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1a3f2bb085
  | 6, 0, 0 => 0x1d87e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xd6bd7fcd7afdceddfe9dbbffffa81fff503f53f87ea7f0ffffff00408bf52a07ea540afcf98ffbf754ad5fe15abf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc62c55cc78ecc64cae8d9b7fff001ffe003e03f87c07f0fffffe000003e00007c000007cf980f9f3000000601833
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (75, 11), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (23, 19), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (29, 25), (30, 26), (90, 26), (31, 27), (91, 27), (71, 67), (75, 67), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (92, 76), (79, 78), (94, 78), (90, 82), (87, 83), (91, 83), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [7, 7, 7, 15, 75, 28, 15, 29, 77, 15, 30, 23, 28, 23, 29, 23, 30, 28, 29, 30, 90, 31, 91, 71, 75, 71, 77, 71, 75, 77, 75, 90, 77, 92, 79, 94, 90, 87, 91, 92, 87, 93, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [3, 5, 6, 11, 11, 12, 13, 13, 13, 14, 14, 19, 20, 21, 21, 22, 22, 24, 25, 26, 26, 27, 27, 67, 67, 69, 69, 70, 73, 73, 74, 74, 76, 76, 78, 78, 82, 83, 83, 84, 85, 85, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 7
  | 6 => 52
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9011aa1ec921ccdc246ebb4beca4c0e983008e76ae25b422a1dc10c
  | 6, 0 => 0xfa348c1cf50d26ade976a105dd5a738fdc60e246d48f48f4d357ed5bcd262db2ca612a65c819a5d8bc7f6cbabc52f1bbbaaba8f4b9a2527caf020a17a9a734dda8bf9914a7c2754fa6646c86a0e921909e2506ba99c9191d97ed192a901bf6448f0f263d8d8a200e8aeb174889ad683a848c29c183ffe23770c477316f3218d16ce38f315fd5ebf55da51c825c01bfb5525fead34a24ff6742d540703ff00e5c3d43f7053c15adae3178bb0022f69df51dd6fe441d317e9213f27ec211cf43e60b902f880974d91a088e6c970285775d
  | 7, 0 => 0xfe90c564fa27f0cbf37fab4aefc707c4e63e0d27de7714cdde02a806dd0337f1dbe94161d89c0bcfd6cbe2acb94a8c52b146d476b0c8aba1abd398e1a3407d8c98d50eed981c673a91cea01a8d056f3f83d52acc755dd770681b177264d78d5f635a9ce34bba7375305b944b263adc022045feb60837428402700567
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000000000000f0c0f0c000000000f0c0f0c0cc00cc0000000000cc00cc00ffff000000000000ffff0000f000f00000000000f000f000ccc0ccc000000000ccc0ccc0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xc0c0c0c000000000c0c0c0c0888888880000000088888888eeeeeeee0000000000000000aaaaaaaa0000000088888888cccccccc0000000000000000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc0000000088888888
  | 0, 2 => 0xa8a8a8a800000000a8a8a8a8aaa0aaa000000000aaa0aaa0ffffffff0000000000ff00ff00ff00ff0000000000ff00ffcc88cc8800000000cc88cc88ff00aa0000000000ff000000cccccccc00000000ccccccccfc00fc0000000000fc00fc00
  | 0, 3 => 0xffffffff00000000f0f0f0f0f0f0f0f00000000000000000555555550000000055555555ffff00ff00000000ffff00ffffffffff00000000ff00ff00ff00ff0000000000000000000000000000000000ffffffffeeeeeeee00000000eeeeeeee
  | 0, 4 => 0xcccccccc00000000c0c0c0c0ffaaffaa00000000ffaaffaaaa00aa0000000000aa00aa00fff0fff00000000000000000ffff888800000000ffff8888aaaaaaaa00000000a0a0a0a03333333300000000333333330f0f0f0f000000000f0f0f0f
  | 0, 5 => 0xffffffff00000000aaaaaaaafafafafa00000000fafafafaa0a0a0a000000000a0a0a0a0aa88aa8800000000aa88aa880000000000000000ff00ff00ff00ff0000000000f000f000fcfcfcfc0000000000000000ffffffff00000000cccccccc
  | 0, 6 => 0xffccffcc00000000ffccffccffffffff00000000c0c0c0c0fff0fff000000000fff0fff000ff00ff00000000ffffffffffccffcc0000000000000000f0a0f0a000000000f0a0f0a0fcfcfcfc00000000fcfcfcfcffffaaaa00000000ffff0000
  | 0, 7 => 0xffaaffaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1225104051103c1014428938d510a24c2d44289207510614101440c20405
  | 6, 0, 0 => 0x10a251880610944151a610a061800664428945d610a7d105e61090d105a610945d500670a251040611b25105a6644251054610a258380610a2515c0610a242040610a2515806109441554610a2530406
  | 6, 0, 1 => 0x10a2513006c0a2510406109061500610a251bc7610ab91b40610a251b00610aac94416109a91040610a251069610a26804b610a267040610a251055610a25175a6126251940610a25106468ca2510406
  | 6, 0, 2 => 0x10a45d800610a25104d610a24185a610a19104061350d104066442910606d042894416709441500610a25d8406111060500610a2510736110251040610ac91040610ac4f0406644289061610a2412006
  | 6, 0, 3 => 0x10a251078610a44181a6137245040610a251d816
  | 7, 0, 0 => 0x10a25106101c428946f040700428945d0184289441740710a25106001c064428944160042510540184289441380710ac4944101c4289a11040713728944101c428944f040710a25844101c010a441800610a25105401c42894410077
  | 7, 0, 1 => 0x10a241840610a24344101c4289441b40712628944101c428944101a710a7c944101c42ae251040710a25104079c46ca251040710a25106501c428944100b764428944101c428944504070042894416984d4a2510407
  | 8, 0, 0 => 0x10a2510406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7657fc00110afaf2eafffef585cd1790658fffa807ffca0aa8f242f57e85d7cdbf9ae5fc7657fe4ebdfffffffd00110
  | 0, 1 => 0xd2c0aa9ae4f45645be0aa5fdf7dffd00110c7657fe0ab5f5d7cdbd00010fadff57f57f8afaf2eafffef5d7cdbf0aa5f
  | 0, 2 => 0xc7657fe4ebdfc7657fe4ebdfffffffd0a91705200a80a8075d7cdbf9ae5ffadff57f55b05d7cdbf9ae5ffadff57f57f8
  | 0, 3 => 0xffffffffffffafaf2e800100389a801b1420fffa8afffca7ffffffff57f8fadff55001100000002ffeefdf7dfffdefdf
  | 0, 4 => 0x5d7cdbf9ae5fffffffffffffc245756443d8ffffffd00110fffedbfffeffc7657fe4ebdfa283240651a05050d1500010
  | 0, 5 => 0xfffffff4ebdfefef7fefffff87252ea4ebcfc7657fe4ebdf0000002f56e8fadff57f57f8ffffffd00110fffffff9af5f
  | 0, 6 => 0xfffffffffffffffffff9af5fffffffffffff05200aaffeefffffffd00110afaf2eafffeffffffffffffffffffffffdb0
  | 0, 7 => 0xffffffd00110
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc360378000000c0f080187e4000cc0780618fff0007ff800000f000007e00c0cc879861cc36037e469dbffffff800000
  | 0, 1 => 0xc0c08018604006001e00819cf7cff800000c36037e008190c7cc9800000f00ff07e07f80f8f0e01f7e60c7cc9e00819
  | 0, 2 => 0x36007e069dbc300366461daffffff81f8070ff00f81f807006cc1f80e19f000307e00000c7cc9f98e1d000fc07807f8
  | 0, 3 => 0xffffff81f7e60f8f0e0000003c9fc81b9624fff00ffff807fffffffe07f8f00ff00000000000007fffffcf7cfffdefdf
  | 0, 4 => 0xc7cc9818604f36ff7fe6ffbc000306401d8ff8ffe000000fff001fff819c360378061c2f383360671e2f070f1fe0819
  | 0, 5 => 0xffffffe469dbcfef3fe5ffff0300060061c2c06031e409d90000007e07f8f00ff00007e00fffcf800000fffffff98e1d
  | 0, 6 => 0xfc7ff9ff8ffdffffff818604ff8ffe7ff7fe0ff00ffffffffc7ff9800000030f060067e20fffcff9fffffff037fff800
  | 0, 7 => 0xf36ff7800000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 5 => 5
  | 6 => 23
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x88528af4669d51a24fc4d10141f5707b0028f378
  | 6, 0 => 0xfb1bb63cf5c2c6e4ec03eb5ddc0183aad9667cead6e77afcbe3b3695af7f30faa9f3fa279b7ca6cb92613ec48b9e63277983716e72f21ec06be170165eaae25250338ef64c9f65674664ce11440e0fe824af94bf241be5fc0007b398
  | 7, 0 => 0xf0660ed2ec0b32d9dc0183aad309f04abf6890afb6d73b30937eb9947fb0708f59870de039b48ded315bc6451a9ed4b00ab1a88402205305
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x28d0200d001880058d0200d13408034002200
  | 6, 0 => 0xa1000000000000000000000000000061000034040000021000000000000121000003840000000000034040000d01000000840000c010000048400000e10000340400000a100003404000006100000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_79 roots_79 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_79

namespace S_123
def pairsG : List (Nat × Nat) := [(35, 3), (43, 11), (75, 11), (51, 19), (90, 26), (59, 27), (91, 27), (35, 33), (35, 34), (43, 41), (43, 42), (51, 49), (51, 50), (59, 57), (59, 58), (122, 58), (75, 67), (99, 67), (75, 73), (75, 74), (90, 74), (90, 82), (91, 83), (115, 83), (90, 88), (91, 89), (99, 97), (99, 98), (107, 105), (107, 106), (122, 106), (115, 113), (115, 114), (122, 114), (122, 120), (123, 121)]
def r1sG : List Nat := [35, 43, 75, 51, 90, 59, 91, 35, 35, 43, 43, 51, 51, 59, 59, 122, 75, 99, 75, 75, 90, 90, 91, 115, 90, 91, 99, 99, 107, 107, 122, 115, 115, 122, 122, 123]
def r2sG : List Nat := [3, 11, 11, 19, 26, 27, 27, 33, 34, 41, 42, 49, 50, 57, 58, 58, 67, 67, 73, 74, 74, 82, 83, 83, 88, 89, 97, 98, 105, 106, 106, 113, 114, 114, 120, 121]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [135770274988803]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe19316bc
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af000f000f000f000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23c8d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe737de676fffff8054ffc82ffabfc3f0f878fffffffff9becf7fefe737d8054
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc731ce676fffff0000ffc00ff80f83e0f878368fbd57f896c72aefc731c0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (7, 6), (15, 11), (43, 11), (75, 11), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (23, 19), (51, 19), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (29, 25), (30, 26), (90, 26), (31, 27), (59, 27), (91, 27), (35, 33), (35, 34), (39, 37), (39, 38), (43, 41), (43, 42), (60, 44), (47, 45), (61, 45), (109, 45), (47, 46), (62, 46), (51, 49), (51, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (122, 58), (71, 67), (75, 67), (99, 67), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (92, 76), (79, 78), (94, 78), (90, 82), (87, 83), (91, 83), (115, 83), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (99, 98), (103, 101), (109, 101), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (115, 114), (122, 114), (124, 116), (119, 117), (125, 117), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [7, 35, 7, 7, 15, 43, 75, 28, 15, 29, 77, 15, 30, 23, 51, 28, 23, 29, 23, 30, 28, 29, 30, 90, 31, 59, 91, 35, 35, 39, 39, 43, 43, 60, 47, 61, 109, 47, 62, 51, 51, 60, 55, 61, 55, 62, 60, 59, 61, 59, 62, 122, 71, 75, 99, 71, 77, 71, 75, 77, 75, 90, 77, 92, 79, 94, 90, 87, 91, 115, 92, 87, 93, 87, 94, 90, 92, 91, 93, 99, 99, 103, 109, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 115, 122, 124, 119, 125, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 3, 5, 6, 11, 11, 11, 12, 13, 13, 13, 14, 14, 19, 19, 20, 21, 21, 22, 22, 24, 25, 26, 26, 27, 27, 27, 33, 34, 37, 38, 41, 42, 44, 45, 45, 45, 46, 46, 49, 50, 52, 53, 53, 54, 54, 56, 57, 57, 58, 58, 58, 67, 67, 67, 69, 69, 70, 73, 73, 74, 74, 76, 76, 78, 78, 82, 83, 83, 83, 84, 85, 85, 86, 86, 88, 88, 89, 89, 97, 98, 101, 101, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 114, 114, 116, 117, 117, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 157
  | 7 => 893
  | 8 => 571
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef931cf2ed1da7a3c3dd202eb72ac14d984dfdf967a7d7106514e72158628840578b327b0586e7a1
  | 6, 0 => 0x591270ca587b725455f1f0d75250c22a4ef32be44de112b24d35c7754c3ad54c474e42ca448577c841a930623e0c10933dfa42e33d97d8f33b519c1d378053da34c73f50334a799e31e8f21c31a8603630ee7ddd30d6b87e30abcfe52d2dd5e12c0753bf2b1d497c29eb0beb275e69d92740079226ff568125a4125123dc2e592334031e2144e4aa212aff5420c376241f17ab521e24cc6b1e01fe2f1d3112a31cc1f5141a72adde1a06f2e8186d6274180b547b176408711435037e135026fd12654c7111fdfeb210acffa40f0a1dfb0d88012808806b890782a49d06be4a040666a7f4062a8c40056c74f103eb20ac038b741d03689ea70015708800131b17
  | 6, 1 => 0xbb53851eb96108cfb89bcf64b8806456b4eaeec4b3824735b35fd6a8b1c02771b09b4353b08ff6e1ae650bbeadf4fb33ace98f57ac1f66eeaa3d18a0a9b30387a995e123a834975ea79e6ee7a5fae664a44ca6e5a2fbf173a14d377ba1373b57a03cb75ca0079e459ebd13369e9c151c9a628bdd9a26a22095e6e68c90b12b29902bc8378e3729518d3a6ae58cf6f2258c03d5198b72df238a1c07df89652b60885f85bb87388e1083f92f9f83d789c97fedfbfd7f56cc017de108e67d9956867c8810d37bed5e997946a9857888e49f76f7c25d76709a23735f3f9071ccfec96fa5b1786d97cf276b333b416a043815682f253462ced5675cb52d155bf2c2b0
  | 6, 2 => 0xfd644e29fad201cbf516e376f4b8bbebf02af2d7ef9b8074edfcb2cfe90c3f27e4aa7be0e42a0b89e3e3b4e9e0f4151ae0ab7018dfe1b918de94c235d71d5b42d37c4853d2d1483ad1623cedd12d4ba0d0d96b33cebf7225cbdd043fcb22d2deca0bf495c8a790dbc800ebd8c001035dbe74452d
  | 7, 0 => 0xef35fd40eee0ab80e150fb00de1f5230dba4b770db22c3a0d8242e70d1cb5990c63f5740bfe21200b7efc6a0a4850980a35e04f0a21bcd409ec861709a31386098bc15f097f32020932ec6308a7947a0891d3ec0848e6ad08221c860759f2120752c67506eb86ba06e6829306c3818c06c1b9a90679547206702c4b065e0f150657949e064302cb063d997d061fa530060a6a3f05d95f5205af99e505adbcb60530365c04efe59204e6c9e204c274a204bc7839048d3243047879110443e53604107b140401179903d2fb9d037f1b6a0347375c030753320304e10f02f6ee5302d6b59702026998015106fb01357188012a99ce00ef0bbb00e3454100c524d8
  | 7, 1 => 0x21fa416d218ad0ea213031da210ff91e20e2980520b904b820a3afea2086e9f02038f660201b7f3d2014f6c61ffd3ea81f3b29621e8a6c641e2dbf171de860ee1d29b4671cd9d5571cbdc7791cbc460c1c34e91c1be5404a1b56186d1a8d1ef61a35a33b19a4c4d71983c6bd196d30ed195bc1fb194a850619147db718de981818a97400188f621c1827dd8517bf34b41776e90c173e0bcc16d9da4615ff901315ea385a15e8205c15e7beba15c774961566e0e2154a3d7e14abf76d14878960146ac20b13a9910b1390db401368af251268587c12663008123d134912373fbc1212276e11c1248411b81b0611b65e7d113d029c10ffcc9c109ecf34102d0207
  | 7, 2 => 0x32ef4f8132a63d7232836293311bb38730fa868e30c1874830773b9f2ffe65202fd2a0652fcd11ba2f2ce4cc2f0fa6db2ed863452e93880f2e76e85e2e50538c2df7d7e62d0125432c896b612c5edd722c4e53372c2da7712c0bc31d2bcfc2fa2bb070592ba14e5f2b8c9e672b30777a2b1223ee2affe2af29fc97fd29f70e1b29cea10f29a875a9299981c928f126a7286f23d6284e781027e3b14127d140f8279a93582786bf9e276c2fea26eefae1269334e22664abf42650a4c8262d349525efb29f254d36b02547761d24ee7af2247c4652245d917e2406017c23daaaca2372de31234afa8e22c675ca22b40581227d28bd22776461226261b721fdaa3a
  | 7, 3 => 0x48d1af474807e49647bc257a473d2f164730400246e089c0462622dc46163cbf460a847f45f52a1745c8299145799dfe4537fad1449cab7f4489e84f446036eb443f9e3a44046dfa43c390384367ef9142ae8abc42aa1d8c42610e84421dfd194213ee5141f3428b41760b73413b52414131d7c84012c50a400fab323fe037683fdd1e233fbca9353fb6e17b3f947d1a3e7239e73e06d4c33dda4dfa3d0fd5443ca96c023c7aba583c58cffc3c1464d73bdd40a63b6aee903b0067963af589933a9dbba63959903239529d45390fc92638a5bb7e38660cc73813403d37e3cd1737b651a037020222367e9fd235b46c5e34fd8f94341521d83383810533496db6
  | 7, 4 => 0x5dd1ec855d92dd205d31d48c5cc9d68f5c1c1bfd5bf685265bf3cfaa5bc1c96e5bc0aead5b73dee65b5bdba75b4ffbac5af9d14a5aa9b1995a6aa0d55a25d2055a206e635a0a627659ff99ab59ea3ab9594858075946a1c859064c0658d6503158bfd767589ed94d589dbf2d577cac46568b7174566cd1dc556324d554ff352254e2d8f75465500e5428944e531b31dc52b0354c51a24ba950ceb41550145d9c4ff6f9aa4fd18dc94f794c924f27baa24ef1dbd54ebea1d94eb6b8364ddd2f934d7743cf4cbe08404ca5cd304c905fe24b96cca04b8386e84b6ef1854b4903c74b3f64b64b12ac7449e9b3e049a723c64991c11b494b677549230de648eba986
  | 7, 5 => 0x6ef6d0246eedb2f56e7d88a06dbcc31a6da735336cf2dada6cb4568c6ca771dd6c566ef36b60ac376b47c2456b12a4786af397156acb82e96ac05b686a92bb126a42d5ae6a31dc9469c45803695d184868e4647068b4945968afb55266ec538866be6e8f66b576c4669b509e6615b50d66028f3c65977d33659299fc65687fe1653b971b6524d4b464e4a61b64b776ef64b2fce363d279b56348960b632d2c4362d2e047629bae856285ff326284f4e4625c6f0161f3953a61a13318617e618d6145a55360c1d61d60b4ef9f6053c8c35ffdaa955feac0205fc580cb5fbd65735faf4efa5f9f1ce55f76212f5f57bf115f11bd2a5e1dd2775e0501665dfc1d03
  | 7, 6 => 0x8020558d7fda25ca7f8ef5e37f8209227f55dcc27f480f877f2dd79a7ed13a357ed0b8e97ea90e1a7e5050487e48a8c87e09bf007ddf8e827d6d98b07d65569f7d60e1747d475ee27cf31fba7cc9d9287bfdb00e7b92d5907b8e61bb7b6b18137b694c667b4e4f277b31f1ee7b031a167afd222979f9f23479aec8e679a807f8795538f8793314d17911f3f0785e2012784bffca781e80ad7802883377d0a06477befed677bbcf0c7671b0da75e5f458759330d274e82d5474e708f1748405527322e94972edbd66729e9395727e39a0725cb801722e46e5719c77ad7197f3937154756370a4d5f1708c04e07086a13e70303bef7014f6926fc74e8e6f0d3104
  | 7, 7 => 0x934dcba792ee7fad924bba12920424a691c34b28903b4e118ff38e718ff1716e8fd1371a8fc166988f7464008e2201e78e112fb38da15e9c8d9e0b298d83b57c8cf3e6278cd40c6b8c384a368bfecba98aece8ca8ad0161b8a49a06c8a42d28689f1cf9c89a4f14a8973e9a48904c67088dc4f8288c2365688aff7cf8822531b87e64047877ec3c386f8adcf86e0ebc5868e905285d32e13854461d38525970f851d445d84b54a5f8496e31e848c588a848b7019846045eb840eb8c683e9d2f583b5fb2483b3d109834508b68323c835831cc39282af60f182a10da8828006c482483f6781f164978159c9f081287f518107d38b80a9088980980f6f8095b288
  | 7, 8 => 0xa450281ba40dcb03a4043e04a3cc07efa2d4b0bba29e7d11a2872c1ba27a91eba227b933a223167ca1c29586a1a089eca17419bfa1531ba5a13bc272a0d8e4b1a0418552a0250ea39fad2f639f9ed0dc9f4117129f15fc5a9ef5815a9ec3dffa9ebf4db09e5a14da9df28d6e9dede79d9de6791a9d94ea5e9d73ec449d3a72f49d1992669ce251a19cc42ee09c542b6c9c1267809bab27c59b02a3d69a5a1d3399e47d499982f66d994cd34e993a63059903864198e9afd098b731ef97da6f5a97b68f5e97acbdb1979656a2978427f596ec295d965daa899658fa6495a3c70c955a5f7f95100f3094b41c9b9408cea493cc745993bdf036939604c3937441ff
  | 7, 9 => 0xb5a4d64fb55bb435b549a218b4f8976bb458c049b2df2d80b2c888ccb2ab907ab2943e0cb288bb04b285ef2ab2789a5bb25f9167b2115aa0b17be717b07990e8b03607c1b0121dedafdf39f1afb30629afa095e0af5c0aa0af489187af44ccefaf153b88ae996afaae322b3fae1cc239ad89a750ad87244fad2f30b1ac564c50ac34a959ac2c6002abd3d6c8aba72123ab8a89bbab3cbf45ab1a4f76aaed7a6baa61763caa2db708aa2adcf2aa1d5a1ca999d69aa9872644a94cc000a92a36fba8e39f53a8e14650a8b1eceda89574a1a890d603a8630809a7ff7700a75d0740a74051f3a73b2015a71b6004a659c14ca61f83cea5b70c88a506fc81a4d2bd8c
  | 7, 10 => 0xcc9c318dcc512f00cb214f4fca9be243c9dadd85c945605bc926dd4dc90ce22cc8c8c453c87f1780c83e3575c7d6f5bac77f9ae5c72e71cbc72286edc5d9fc4ec56630fac560cd58c52f5436c4a68e92c3e25d53c3246cf4c2896ba2c2832fbac25a6ca3c1ef4465c19b1954c0701164c04b40b8bfd1c4f9bfcbdab7bfc77b96bfba1f23bf9ad728be8e421abe778807be642babbd8e384ebd6b62d8bc90e203bc041709bb85f904bb808e45bb52d5edbb2066aaba3f7f97b9ff00ceb9c9d91eb99cdd83b94cd0e8b89a4bd5b864182bb7a1f54db7a087e6b79a0350b78e6097b773a68cb7599c14b739b4d9b718b6bfb6a7b82db659775cb5f80cfdb5f12616
  | 7, 11 => 0xdffab773dfc9c29bdfa6d682df8152ffdddef28adda7b50cdd8c6fafdd6ea5dadd557fccdc7bc685dc3e8f5edbef145fdb6cb036db3e52f8db2d59dedb15adefda4d867dda335120d9c529f5d92e0852d8bcdf0bd8384455d827909cd804c260d733d6d4d6c99e51d692fa7dd635ac7ed633f60ad600ba5dd5723b89d538babdd4fc1c9ed4f474f5d475720fd46da0e1d4441355d4098521d404650dd38c86bfd37c4853d318f34ed317b4a8d2f714ded2a1d615d275bea4d258c873d17678aed1187107d1154594d0563805cf194fc1cf007eb0cecab364ceb9b6ddce88f500ce6f4b48ce0d0bd6cdd9d967cdb60cafcd97494dcd679067cd221a8cccf20270
  | 7, 12 => 0xf0f817f0f0b3b958f0af8180f09c7637f0980234f0804fb8efb97255ef02c9ffeeca0381ee8dc377ee5d2287ee5c41c7ed784389ed4b5bdbecd489f7ecb4b06aec9bdf59ec470c6eebfd92eeebf8487bebebb64deaae9416ea8d6319ea86bbddea57d1d5ea43a18ae9930e60e90618cae8bcaff8e7e61875e7dad2e7e7bab1f1e7aefbcee77ea3e2e73c13c8e6e90fb6e62c638de5f53b92e53bde67e53031e4e4d3fea7e4cb9d88e4c98a1ce44e4120e4191063e3fe676ce3e75bade39f7481e39a10dfe392bed3e3796519e329c42fe302cb13e2fc2e01e1b23c2ee16b748fe142cbc3e123dac1e11a9fa8e1090e79e0f4151ae0943642e05e3736e04c7110
  | 7, 13 => 0xfff47b90ff8b23f4ff0e5f39fecaa413febf3b6afe998873fe4105c2fd703dd8fcef2995fcd4e632fc09642efbe86614fbcbcc1dfbabf493fba7e961fb763187fb3a3182fb33ed66fb127e70fa7ade33fa61d661fa4d8e88f98a7508f90ad869f8de6a1ef8d9b3a1f8c8ba87f81ac2d4f7c9170cf7aedcd5f79687fff778a92bf75b0221f745ec1ff72cb833f71c100cf6d31acff69d2a58f66e5f27f64e45d9f5b5b326f55246cef477ebd1f46d3991f439fde4f42e5b26f417d57ff3e928d1f3ab7f10f3991c26f389c1def33ec79ef328c44ef2eaf353f2e1f960f2840f3ff1f17597f1df73fef19545e5f1910b3ef189779a
  | 8, 0 => 0x1cd5a4781cca14431cb620801c4f9d401c429a3b1b7a5e6c1afe2ed519a1e116194af0fa18f6971718d249fc18391aa417beeb92173498bd16d17ef21682b9f015ecdf7b155c76d31435e5a913b9b29913172ba7127e084312034bf411f56dd811aa665d11a74fbc118dea8810cf47f70fc3b1df0f3fa5900ef080450dcb36fc0c5d09e50ae817350a7b81a90a6e173a0a39349c09de22d109d344ce09c00ece0909b38808f35af20833f08107c4f17b078c23020765cd41074f616d072f7f9a069910f806932413068a022605cadbbe053879fc04dcbd2404d9263804c0635403ec781102c61e3b02aad2c500e34df100ddf2a300cfb35b002744610004f5fe
  | 8, 1 => 0x375cae673758d8c1366daaa536650291360b263135758c3a357573b8356ddc44355a4c3b353ad8eb351f28e734fd8f943415ef4933c660013396ca9332f7a626320ae77e31cd2cc2316461b031506f2e2fa0f73f2e5ad0f42e4d59812dc2dfc42dbc729b2d8fa4172d85324f2d1dfdc02d121e5d2d0125432b7606152adb030f2a4383fa29d9da5e29bd37e2298a64c928e43b1e2866c5e22816e25227700177263c19f42629e4ba2617efd52617deba258b089325050bbd243471a123c8f7f12337f35b22f9a6db22b25479224ab559213adaef20ed1b2620d44a1520b83af5209f67771f598dcd1f233dd11f17362a1ec5cdd51d29cf891cf51ab41cefb712
  | 8, 2 => 0x586e33b05783654a57071c3856eedb8a55cccda355ca6f1f55b56957551b02c1547a381d53064a7252d9dbb352c2d72051b14ff250a5f51e506d53d84f47666b4f3dc68f4f23b3f54ea4dd984e0b92d54ddd2f934dbc31794c94147b4c197ce34beff0934b68370a4a3e12424999d4f84982a83a4824c61847aa86504732c7a14729fcca4719203d467d24f346710d20465f8381460f732744bce07c41063c8740c7e707404f1c0b3f87c6973f6bf1183f20088e3ef803273ea9d6383e70b6583dadee153d4653de3cecc7523c82caf53c5a87423c1a0eb13bef7fd43ac240543a8b17bb3a2319be39dce9fb3991ba143958a0f338e1339038b59803379bce51
  | 8, 3 => 0x7433b9e773f5bfea73d65445722d9dc0716e180b6ffad12e6efb5b9c6ce1db266cd927386ccba2d86c3fb0cc6c2af9786bdfc9916aad1ab569dfb634698745fb696c7d4d67f4ec4c67c3833567bbebc16731f4e2670c27f966a00faf6684927765a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185640b0b2163edca6b63c0dad36379968f634f8431632cf8986310ce0162d211796256236e61c4ca0961aab76f615fcb71611f4c9560c1d61d5fe8db155e76f40d5e48a0085e10b92b5df314645dea7cb45dd1ec855cf92bd15c1c1bfd5c0c17015c09abb45c0251495bd2cef05b642e405abc8ed05ab1743c5a85d80d5a659f515a3189ca
  | 8, 4 => 0x898adeb0891d8b73887fc31787d44ae6878bfb7786ca8c49869920c3863e8dca85618e7784bdd5fe84a4eb09847d64f583f51b858379858d833f5a1382a10da882912c538245fc6c81a96b4a81825f16815d8ac980bf2f298059a2527fdacc907f602ab27f3218677ebaad3e7eb1fcf27e66cd0b7e439ce07e29b6107e221e9c7df89e587ddf8e827dbe67387d7af2fe7c64df8a7c5139427be06ce07b6994847b560a617b4f81ea7b34b1e67b0410d47a72d5957a4a86af7a42ef3b7a0189a8799d71c779413ee2789c2ad67857ef79781bbe8877c7e01a775fe21d76ce8273769239d875ae762f75a338447588bd357579939174c2d76b748f851c744b2fc6
  | 8, 5 => 0xa8249728a7d6ccb2a6c36e48a6b6a45ca69ea38aa641cd3da5979a20a54897d8a477d151a390573ea2dc573ea1227608a114e636a02f27be9fe86e8d9f4b0f349ea809f79e5a8fd29e5105519e3da5289def3eb19ddc40279d99e6009d4346a79d1ccf2c9d058f449cc887c49c2db8489c1f487c9bf7aabf9af6d94b99f353819980045f993d545b9904f52d98d0128f9856c76d980b978696d0746a96bfd52d95beaa369575775e93ef512a93e7b9b693b2d718936e5d7d92e0a5cc92b76c1d926cfd6e925f47ca92251e76913ca0a890cc628290bdf7528fe26d8f8f7e85b78f7e68f48ed83cbc8dbb17a38cf9d90f8c564a1f8b44b64e8abc432d89db1175
  | 8, 6 => 0xc25a6ca3c23db30dc1c961a3c1a17268c05ae385c01f313fbf203be4beaa9bedbe7b3d42be46a967be3cff8dbe33af47be2a3a58bdd5bfcebdadf2e6bd29a123bceb6dddbbe65413bb8c1028bac7e909ba7e2584ba6412eaba5dd02cb9eb58bbb982696eb94a71c2b91526ddb8cd6844b87c35b6b7f3667ab7730209b7304f88b6e81122b6b87180b4c0be46b458c049b3c7609fb359fd8cb34f9867b2eae545b2b63c12b288bb04b1c03c6db1994c30b12b8a76afe6373aafb0ccd5adeac070ad8c860fad3efc7bad2b887fac857047ac6a2aeaac0707d9ac040c56ac03c689abf439c8aba938e9ab623f55ab2c30bbaaaa1b96a9dcb0daa854886da850758b
  | 8, 7 => 0xdffc3c88dff6d8e6dfdbee33df752a01df3cd311def13f23de404264de08c5adddba91e8dd836026dd75a262dd2676c2dcdb46dbdcae7700dc7feceedb8f2005db78bcafdb22e5a3da86ce86da3e4308da3bba91da1f979ad980a4dad8b7690bd8a058a1d89d5671d896bd45d819862dd7eb251fd76b586dd6d9413cd6a54b75d66023efd637f7d4d5a17579d569930fd4289873d4029aa7d3803890d3261dd9d303e22ad2fc4ab6d2ef6187d12428ccd0cad57ccfe6e6c3cf539ec1cd75390ecd221a8ccbf8a2e1cad798a1caa8a944c992ca3bc926dd4dc8f62405c7bf2e41c7781183c6961c3bc5abd254c4fea445c401c7bcc35c2706c31a71ffc267a10b
  | 8, 8 => 0xff42f187fdcbb131fd92398ffc481500fbdf11d5fba678c4fb7f6cb6fb5af1a9fb4c7a98fb443382fae7ba87fad91c3efac1d76bfa8ae9a3fa76a784fa15893bf9305a69f874fe18f652c9b4f5fca222f5d284e5f5a49bf4f50052a3f4a87c20f4062968f3b5d1abf3481209f2510bcaf1551f9cf13d25b1f11ca230f0c94cbff08bbb4af023cf4bef602a22ef463ff4ed4cb68ceb9a0147eb937f53eb6e52dfea52f08fe9c11186e98519f3e955a311e93f53c7e90c618ae8b01f58e7919837e61bc707e5b9d19ce5b3348ae48b24f7e3db6be9e39c45fae2699555e1daa23be19d2865e145aa89e02ff8c6
  | 9, 0 => 0xfbb07c3fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eb2f317faac905a35a11191f49222e770904481bd85e9baae6ec382776aa615616992b6f75c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13d421e44343d60ba31caa44b2fa86fe72efa42272eaf12402a92cbe42a8b347015d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00aa00ff00aa00ff008800ff008800f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000
  | 0, 1 => 0xee00ee00ee00ee000000000000000000ff00aa00ff00aa00f0000000f0000000ccccccccccc0ccc0ccccccccc0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff000000ff000000ff000000ff000000aaaaaaaaaaa0aaa0aaaaaaaaa0a0a0a0ff00ff00ff00ff000000000000000000ff00aa00ff00aa00ff000000ff000000
  | 0, 2 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0fc00fc00fc00fc00f000f000f000f000ccccccccc0c0c0c0ccccccccc0c0c0c0ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f00088888888888888888888888888888888
  | 0, 3 => 0xff00ff00ff00fffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000f0000000f0000000ffffaaaaffffaaaa0000000000000000cc33cc33cc33cc33cc33cc33cc33cc330000000000ff00ff00000000ffffffffcccccccccccccccc8888888888888888ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 4 => 0xffccffccf0c0f0c0ffccffccf0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00ecececececececec000000000000000055555555555555555555555555555555ffffffff55555555ffffffff55555555ccccccccccccccccccccccccc0c0c0c0fffffffff0f0f0f00000000000000000aa88aa88aa88aa888888888888888888
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333333333333333333333333333fc00fc00fc00fc000000000000000000ffffaaaaffffaaaaffff8888ffff8888ffff0000ffff0000ff000000ff000000aa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaa00aa00aaaaaaaa00000000fffffffff000f000fffffffff000f000
  | 0, 6 => 0xaa55aa55aa55aa55aa55aa55aa55aa55eecceecceecceecc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500ff55ff00ff55ff00ffffff00ffffff55aa55aa55aa55aa55aa55aa55aa55aaffffffff33333333ffffffff33333333ff00ff00fc00fc00ff00ff00fc00fc00ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 7 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaa0000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffffff00ff00ffffffff00000000fffffffffff0fff0fffffffff0f0f0f01111111111111111fffffffffffffffffc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 8 => 0xffc0ffc0ffc0ffc00000000000000000ffff8888ffff8888ffff8888ffff8888fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffaaaaffffaaaaffff0000ffff0000ff888888ff888888ff888888ff888888
  | 0, 9 => 0x77777777777777777777777777777777eeeeeeeeeeeeeeee0000000000000000ff00ff00ff00ff00ff000000ff000000ffffaaaaffffaaaaf0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88ff00ff00ff00ff00f000f000f000f000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 10 => 0xff00aa00ff00aa00ff00aa00ff00aa00cccccccccc00cc00cccccccc00000000fffffffff0f0f0f0ccccccccc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0f080f080f080f080f080f080f080f080ff880000ff880000ff880000ff880000ff55ff55ff55ff550000000000000000ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 0, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffaa0000ffaa0000ffaa0000ffaa0000aaaaaaaaaaaaaaaa5555555555555555aaaa8888aaaa8888aaaa8888aaaa88880000ffff0000ffff0000ffff0000ffffeeaaeeaaeeaaeeaa0000000000000000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 12 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffffffffcfcfcfc0000000000000000ff00ff00f000f000ff00ff00f000f000ccccccccccc0ccc0ccccccccccc0ccc0ffcc0000ffcc0000ffcc0000ffcc0000000000000f0f0f0f000000000f0f0f0f
  | 0, 13 => 0x9999999999999999999999999999999966666666666666666666666666666666fffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00f0000000f0000000f0f0f0f0f0f0f0f0f000f000f000f000cccccccccccccccc333333333333333333333333333333337777777777777777
  | 0, 14 => 0xff008800ff008800ff008800ff008800ff00ff00ff00ff00c000c000c000c000cccc8888cccc8888cccc8888cccc8888cc88cc88cc88cc888888888888888888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffc000000fc000000fc000000fc00000033cc33cc33cc33cc33cc33cc33cc33ccff000000ff000000f0000000f0000000
  | 0, 15 => 0xffffffffffffffff00ff00ff00ff00ffffffff00ffffff000000000000000000ffffffffffffffffff00ff00ff00ff00000000000a0a0a0a000000000a0a0a0affccffccffccffcc0000000000000000f0f0f0f0f0f0f0f0000000000000000055555555555555557777777777777777fcfcfcfcfcfcfcfc0000000000000000
  | 1, 0 => 0x4444444444444444444444444444444433333333333333332222222222222222ffaaffaaffaaffaa0000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffff55555555ffffffff00000000aaaaaaaaaaaaaaaaaaaa8888aaaa88880000000000000000ff00ff00ff00ff00
  | 1, 1 => 0xf000f000f000f000f000f000f000f0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffff00330033ffffffff00330033cccccccc44444444cccccccc44444444ffff0000ffff0000f0f00000f0f000000000000000000000fffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd
  | 1, 2 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffc0c0c0c0c0c0c0c0fff00000fff00000fff00000fff00000ffffffff33333333ffffffff00000000ffffffffffffffff00f000f000f000f0a888a888a888a888a888a888a888a888f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 1, 3 => 0xff33ff33ff33ff330000000000000000fff00000fff00000f0f00000f0f0000000ff00ff00ff00ff00ffffff00ffffff0000ff000000ff000000ff000000ff00f0fff0fff0fff0fff0fff0fff0fff0ffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffff00ffffff00ffffff00ffffff00ff
  | 1, 4 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0333333333f3f3f3f333333333f3f3f3fffffffff00000000ffffffff55555555fff0fff0fff0fff00000000000000000ffffffffffffffffffff0000ffff0000ffffffffffffffffccccccccccccccccffccffccffccffccffccffccffccffcccccccccccccccccccccc8888cccc8888
  | 1, 5 => 0xfa00fa00fa00fa00fa00fa00fa00fa0055ff55ff55ff55ff55ff55ff55ff55ffffff00ffffff00ffffff0000ffff0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa0000000000000000ffccffccffccffccffffffff44444444ffffffff44444444ff00ff00ff00ff00ff00cc00ff00cc00
  | 1, 6 => 0x11111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe0033ff33ff33ff33ff33ff33ff33ff33fffffffffffffffffffffffffff0f0f0f0000000005f5f5f5f000000005f5f5f5f00007777000077770000777700007777ffffccccf0f0c0c0ffffccccf0f0c0c005050505050505050505050505050505
  | 1, 7 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffffff1111111111111111000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfccccccccc80808080cccccccc80808080ffaaffaaffaaffaaffaaffaaffaaffaaffffffff11111111ffffffff11111111
  | 1, 8 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00fffffffffff0fff0fffffffffff0fff0fcccfcccfcccfcccfcccfcccfcccfcccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaa000000000f0f0f0f00000000ffffffffffffffff55005500ffffffff55005500
  | 1, 9 => 0xffffffffff00ff00fffffffff000f00000ff00ff00ff00ff0fff0fff0fff0fffffffffffffffffff555555555555555555555555555555550000000000000000ffffffffffffffff0033003300330033ccccccccccccccccc8c8c8c8c8c8c8c8aaaaaaaa80808080aaaaaaaa80808080ecececececececececececececececec
  | 1, 10 => 0xffff8800ffff8800ffff8800ffff8800f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f30000000000000000555555555555555500aa00aa00aa00aa00aa00aa00aa00aaff00aa00ff00aa000000000000000000ffffffff77777777ffffffff777777770000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 1, 11 => 0xffffffffffffffff00aa00aa00aa00aa00fc00fc00fc00fc00fc00fc00fc00fcfff0fff0fff0fff0f0f0f0f0f0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaa00000000cccccccccccccccccc88cc88cc88cc88ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffffffffffffff000f000f000f000faaaaaaaa22222222aaaaaaaa22222222
  | 1, 12 => 0x55775577557755775577557755775577fffffffffff0fff00000000000000000ffff0055ffff0055ffff0055ffff0055000000000000000033333333333333330000000000000000ffffaaaaffffaaaaff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffff00f000f0ffffffff00f000f0
  | 1, 13 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a55555555555555554444444444444444aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffff03030303ffffffff03030303fffffffffffffffff000f000f000f0000f000f000f000f000f000f000f000f00
  | 1, 14 => 0xffff0000ffff0000ff000000ff00fffffffff5f5f5f5fffffffff5f5f5f5eeeeeeeeeeeeeeeeccccccccccccccccff00ff00ff00ff00ff00aa00ff00aa00ffffffffffffffff00cc00cc00cc00cc555555555f5f5f5f555555555f5f5f5fff00ff55ff00ff55ff00ff55ff00ff55fffffffff0f0f0f0ffffffff00000000
  | 1, 15 => 0x333322223333222233332222333322220000fff00000fff00000fff00000fff0ccccccccc000c000ccccccccc000c000ffff00f0ffff00f0ffff00f0ffff00f0ffff00aaffff00aaffff00aaffff00aa0000000000000000ffaaffaaffaaffaaffffffff50505050ffffffff5050505000ff00aa00ff00aa00ff00aa00ff00aa
  | 2, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccccccccccc0c0c0c0cccccccc00000000ff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffff000000ff000000ffff00cc00ff00cc00ff00cc00ff00cc00ffff0303ffff0303ffff0303ffff0303ff00ee00ff00ee00ff00ee00ff00ee00ff00ff00ff00ff00fc00fc00fc00fc00
  | 2, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0eecceecceecceecceecceecceecceeccffffffff33003300ffffffff330033003322332233223322332233223322332200ff00ff00ff00ff0000000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccffccffccffccffccffccffccffccff
  | 2, 2 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffff30303030ffffffff30303030ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ff000000000c0c0c0c000000000c0c0c0cffff00ccffff00ccffff00ccffff00ccfffffffff0f0f0f0aaaaaaaaa0a0a0a0
  | 2, 3 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c33337777333377773333777733337777aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0ff88ff88ff88ff88ff88ff88ff88ff88ffaaaaaaffaaaaaaff000000ff000000ffffccccffffccccffffccccffffccccffff0a0affff0a0affff0a0affff0a0a
  | 2, 4 => 0xfffffffff3f3f3f3fffffffff3f3f3f3ffffffff22222222ffffffff22222222ff330000ff330000ff330000ff330000ffff0033ffff0033ffff0033ffff003388888888808080808888888880808080cccccc88cccccc88cccccc88cccccc883377337733773377337733773377337700330033003300330033003300330033
  | 2, 5 => 0xfff0fff0fff0fff00000ffff0000ffff0000f0f00000f0f0ff00ff00ff00ff00cc00cc00cc00cc00fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffff8888888888888888ffff000fffff000fffff000fffff000f00005555000055550000ffff0000ffffff550000ff550000ff550000ff550000
  | 2, 6 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ff00ff00ff00ff00ff00f000ff00f000aaaaaaaaaaaaaaaaaa88aa88aa88aa88ff00ff00ff00ff00ff00ff00f000f000ccccccccccccccccddddddddddddddddffffffff00005555ffffffff0000555555445544554455445544554455445544ccccddddccccddddccccddddccccdddd
  | 2, 7 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffffffffffffffff0055005500550055aa00aa00aa00aa000000000000000000000000003f3f3f3f000000003f3f3f3fffffffff05050505ffffffff05050505ff00ff00ff00ff00ff00ffffff00ffff
  | 2, 8 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffff5050505050505050f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffffffffffff0000555500005555ffffffff00000000fffffffff0f0f0f0ff00ff00ff00ff00ff0fff0fff0fff0f0000ffcc0000ffcc0000ffcc0000ffcc
  | 2, 9 => 0xff00f000ff00f000ff00f000ff00f00000000000000000003f3f3f3f3f3f3f3f545454545454545454545454545454540000000000000000ffffff00ffffff0000000000000000000f0f0f0f0f0f0f0fccddccddccddccddccddccddccddccddaaaaaaaaa000a000aaaaaaaaa000a00000ff00ff00ff00ff00ff000000ff0000
  | 2, 10 => 0xf5f50000f5f50000f5f50000f5f50000ffffffff00550055ffffffff00550055ff00ff00ff00ff00fa00fa00fa00fa00ffccffccffccffccccccccccccccccccffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ababababababababababababababababccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffff00003333ffffffff00003333
  | 2, 11 => 0xff03ff03ff03ff03ff03ff03ff03ff030f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000000000000eeeeeeeeeeeeeeee0055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff00ff55ff00ff55ff00ff55ff00ff55ffffffffff00000000ffffffff33333333ffffffffffffffff0303030303030303
  | 2, 12 => 0xa8a8a8a8a8a8a8a88888888888888888f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffafafafafffffffffafafafa000000000fff0fff000000000fff0fffffffffffffffffff333333333333333333333333333333330000000000000000aaffaaffaaffaaffaaffaaffaaffaaff57575757575757575757575757575757
  | 2, 13 => 0xffff0000ffff0000000000000000ccccccccccccccccfffcfffcfffcfffcfffcfffcfffcfffcccccc0c0ccccc0c0ccccc0c0ccccc0c000003333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa0000ff00ff00ff00ff00f000f000f000f0aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 2, 14 => 0xffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffff000fffff000fffff000fffff000ffff3333ffff3333ffff3333ffff3333faaafaaafaaafaaafaaafaaafaaafaaafffff0f0fffff0f0fffff0f0fffff0f0ffffffccffffffccffffffccffffffcc
  | 2, 15 => 0xf0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000f0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffff00ffffff00ffffff00ffffff000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 3, 0 => 0xfefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafafff0fff0fff0fff0ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaacccccccccccccccccccc0000cccc0000ffeeffeeffeeffeeffeeffeeffeeffee
  | 3, 1 => 0xffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfccccccc00cccccc00cccccc00cccccc00ffffffffffffffffffaaffaaffaaffaaffff5555ffff5555ffff5555ffff5555fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ff
  | 3, 2 => 0xffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffff00ffffff00ffff0000ffff000000005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffcccc
  | 3, 3 => 0xffffcc00ffffcc00ffffcc00ffffcc00fffffffffffff0f0fffffffffffff0f0fffffffffffffffffffff0f0fffff0f0ffffffffffffffffaa00aa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0
  | 3, 4 => 0xffffffffffffffffa0a0a0a0a0a0a0a0faf0faf0faf0faf0faf0faf0faf0faf088008800880088008800880088008800fffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 3, 5 => 0xfffff0f0fffff0f0ffff0000ffff0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80b0b05418a120a04c18055090441a0c04a8482207050254080b010401ea04010380e0c5058081a0c04a82c04070502541002038180aa040180802005
  | 6, 0, 0 => 0x9060040705025808120c00820256020200407120158460b0101c18096090600422060858080b0101c4009609060040705015808030101c020560f878241103831808020e81c1809609060040703071808120106c18056058080e0c0d0258080b0103032096090440e1306025824180b81c0c056
  | 6, 0, 1 => 0x2020040c170158080b0101c182d6020b03002008018082b0101c4809609060040d0602583e04058080e2460202c0407150258160203830520960200c0407060158500b0101c180960202c04070603d8081805808020060909c04260601583c120881c4809609060040d0601583c120c00802006
  | 6, 0, 2 => 0x1d82c0407120258082b010305c0961d02c040706025872040906004106090e0041306015808120101c6e0560f8101602060b9808120c008203660204830071a8158080203830680560f048220c17025808120101c660561902c040706025824310104c180560202c04300801583c0b038305e096
  | 6, 0, 3 => 0x20489007060158080b0101c1847602048704321015808120c008200f6090440e0c03025808400101c18096230600407030158460b0101c480961d82c040c17025824182284c180560202c042417025808182210c8405620860040703015808400101c7e0560204804191f0f5808121e09854056
  | 6, 0, 4 => 0x204804101f13980808038305e0562a02c040706025808122981c180961902c040c17025808520101c180960202c0407061458a00b0101c180960202c9607060258080b011287e05602020040708015808120c0089e4e60213404070607180818011300e0c602048964a1f81580812011240e016
  | 6, 0, 5 => 0x20483019178f5808460c008204e60202c045f080258085e011287e056020ac0e0c17825808120c0080e5d60215c04072e01583e040581c182f60f0440e0c2d8258080b0101c2a0c6020483002081698080b2c81cb00960915c0407030158160203958180960202c044a06025824180115418006
  | 6, 0, 6 => 0x204830160a831808122481cca0c60f87816020383183c0b0881c1809609060041306191824630118818056058080e13060258086101098540560204804011f0018760b038305e0960202c0407008258160203830c00960202c0e241782583c080101c180560206004192d8f5874120881c18096
  | 6, 0, 7 => 0x2020da0203831808120101c186c60f02c04071202580812011ac0e0c60202c2c43060258081805808323d60f048d40706025808120c00818696020483002340f58080b0101c485160f04830020c8f5808120c19c180560202c182e178258241109898180560f0ac040706025808120c008cc016
  | 6, 0, 8 => 0x58080e061f81582418011d40c0560206004102d939808080101c180560202c040c3a025808120c0405e4e6020483007061cd808720101c182d60202c0407210258081201030e20560f02c040c170258080b010985405602008e0070602580841011240e0c602048300237815808120c008dc056
  | 6, 0, 9 => 0x241103830c00960206004012d801808120c0045e0060206016020813981602038300c0960f0483002081398080b1e01c180960204830023c801824180104c18786021dc0407060258080b0101cec0c60f81016020383183c120a01c18056
  | 7, 0, 0 => 0x2048040c171fc7ce0409060040c00801c080b0101c181004b8102402088305c0970f06022070616c0ae0409060040c171f9c3c120c008be1002b81024183a8305e05702048fa07060bc12e120c0080e0c3e015c76120c008182e04b878300b0101c18097020483002038647ae040c0080e0c2d9edc08120c1b4182e3d381016022481c18057
  | 7, 0, 1 => 0x21183002038900ae04090e00e0c17815c46120c0080e2404b8102402060647c0570204830024421c0ae0409060040c43015c08180101c185b42b810241801210180571d8480407060f812e0409061060712015d04120c0080e2402b810246d038307c7a702048300203a040ae04090610007060bdc000405808182e04b0101607060fc5e057
  | 7, 0, 2 => 0x20483002470400ae8d09060040706015c08120c01c182f3fba2824180101c18067021f404070616c12e120c0080e8c06015c081805808be1002b84830020989818057020611607060bc0ae040c0ac0e0c17815c08120101c183e3f38a024180101c4805702048ae020383012e8a02048303c03831c081244844182e02b81024181e01c54057
  | 7, 0, 3 => 0x202c045f0383012e040c0080e0c3f96dc0807060bc7c5b02b88c2418010305c057020480407060f924e0409060040748815c08410101c183e02b81024184801c18057021041002038300ae041c0080e0c2d815c08121c0080e0c3c381030800101c185b702060182e1796c0ae04090080e0c47825c085e0c12c0e0c02b8108218010305c057
  | 7, 0, 4 => 0x204936070623c0ae0409060049a4c815c64120c0080e2402b8113002038907c05702048304b038310ae044b86004074b015c24180104c1805003810301621830b605702048040c170f812e23090080e0c1f015c08120c058860c3c3810c2180101c180970206004074a830b6e8a02250300203831d26120c008182e02b8782418038905e057
  | 7, 0, 5 => 0x204830020389148e0451848044903831c085e0c008940c02b81024180128802007020483083060b80ae0450984042606015c08120c009400c02b8102418010305c9f702060049e0383012e1e0c0080e242d815c08120101c189d02b81030020389138057020489a6d0101c18e040c02c0e2417815c0802249c00e0c02b87824180101c02057
  | 7, 0, 6 => 0x140480407060f80ae0409060042a17015c08460101c183e02b81024a1130305e0570c02c0407098300ae8a02048300206065c08124181c183e02b87824310101c18057528483002038300ae040c02c040700815c300b0101c186002b87824180101c187b702048ae020383038e2809060040c17015c08120c0080e100e38108c18010305c057
  | 7, 0, 7 => 0x548483002038900ae04090089207060f5c3c120c008ea0c02b878247d0101c180970f0601611038300ae04090080e2a1f015c08120c008940c42b81024a80101c180570202c0e0c1781412e040929c220706015d14040922422070638483002038314c0570225030020383148e040c02c0407061edc3c120c0080e0c42b8101602038305c097
  | 7, 0, 8 => 0x2260040c170f80ae04090600e5858015c0812578080e0c04b8101602038315c0570f0487002038300ae04568080e0c1f015c080b0101d580c04ba280818038305e5b70202c04075583012e040c02c040706215c3c120c20004070638782418060b85e0570f02c0407060fc0ae04508084c0c2d815c082c0c0080e0102b81024aa0c0080e0c7
  | 7, 0, 9 => 0x20483007060bc38e0409060960706025c080b1c0080e0c02b80008120c008204e60f060040c1716c0ae040c008182e4e015c08184002c0407063810300b060b85e057020483002250fc0ae8a11848300203831c3c120c0080e0c3fb810300203831640570f0480e0c178f80aeb109060040706015c08120c01c842f02b810fa0b0101c18097
  | 7, 0, 10 => 0x20483002082dc0ae0409060044a06015c0818058080e0c3fb81024b60101c180570f0080e0c1f16c0ae040101c183e4e015c08180101c845b02b94024180101c180970202c0e0c178f80ae0409284040c5a815c08120c0080e423c38102418010305ca47022603007060bc0aeb409060040706085c24180101c18b302b8c82402038307c057
  | 7, 0, 11 => 0x450a024180101c18e04090600407062f5d1404230600407063a2808120c20c0e0c7190483002060b812e04090080e0c5e025c08120c2ec0407063810048b2481c18057020601616218300ae120c0080eba06015c08125c8087e2e02b8102402038307ca4702060160203a5418eb809060040706015c24180101cac0c02b81024890881c18a47
  | 7, 0, 12 => 0x20483002618900ae120c0080e5606025c08180101c18c202b81024570101c48057090600407063040ae0416060040706015c3c120c1140e0c02b81024180112818097600483002038300ae120c0080e0608015d14040906004071538102418368080e017020480449038300ae04090617e0c5f015c3c18058080e2402b95024180101c18097
  | 7, 0, 13 => 0x21107002038300ae8a19048300203831c3c120c26c0e0c02ba2808980101c183e70f02c04070601412e040906004ca06015c08120c1640e5804b810240224a880e0c7090600407063240ae040906004c808015d141e090600e0c17b8102418218318e057020498c02038300aec50918c040706015c0812620084c0c02b87824a10109818057
  | 7, 0, 14 => 0x678480449038300ae0430860040712015c08120101c18ce02b87c08120c01c182f70f0483017038300ae042f060040706215c08120c0080e1027381024180101d9acc745078300203830b6e8a02060040706271d14040c02c0e0c17b81024180101c2a0c70204830020383196e045082c042606015c08610c0f00e0c02b81024022481c18097
  | 7, 0, 15 => 0x4501024b90101c7ee1e09060040706071c2418038300c2f02b81024180117c2009702048300206040f0e04058080e0c6a015c08122b8080e0c69b81030162210c180570f0601602060b80aed209060040706015c0812268080e0c003848300203a3048057020600407063440ae0409060040768015c3c120c0080e4202b8102402120b87c057
  | 7, 1, 0 => 0xc0080e0c0316c0ae0409060040706365c000409060040100301016020390c1809702048ae02060b80ae120c00818d817015c08180122c0e0c1eb810303c03830b60570235c3002038300ae2309060042417015c3c0b0101c183e02b810300b0101c840570204830d6038300ae1e4c060040706015c3e040c0080e0c2db81024180101daa3d7
  | 7, 1, 1 => 0x1d86004070616c0ae04090600e2417825c08120101c18de02b8102418038305e4e702049ba11038300ae0420860040708015c0818220080e0c04b8112818038305e057090600407063700ae9709060040703015c08120c009b60c02b8ec2418038305e057118480407120f80ae04090600407121e1db4120c0080e0c02b81024180101c02057
  | 7, 1, 2 => 0x206004071216c12e3b090600e0c17825c08970c0080e5c02b810bc180101c18097700480407060f80ae040c020040706015c24180b008260c02b810300203830b64e70204830020380412e120c0080e0c30025c08120c0080e0c6fb8102418012ac5c3d7021843002060b80ae040906004ab0c8f5c08121c01c860c02b810fa2b0101c18097
  | 7, 1, 3 => 0x20487002038300ae0409374220706025c00040581c182f04b0102407060bcfe3e70204830800101c18e0409060960712015c08e50c0080e0c02b810241801031c8007020483007060bcfce0471848300203831c08120101d563e1eb84830020384c1809702048300c0c8bc0ae0409388040c70815c08610101c183e02ba2808120c008482e7
  | 7, 1, 4 => 0x20483002060b8f0e04090600407061fdc081801030325b02b87824180101c18e670f04830110383012e040c110040721015c76180101c185b04b81024574181c1805745078300b0101c18e04059b4040706025c08120c20c0e1002b810306d03830b67a702060ee02038300ae5009060040712015d1404090080e241f381024161c10c18057
  | 7, 1, 5 => 0x4501024570101c18e04090080e0c1f1e1c08890881c185b02ba2846120c0080e24702049d80203bac0aeea09060040706015c64120c008482e02b81024a101098187b70222416020383012e0409009d20706025c3c120c01c18e802b8100407061fc7c5b7021043007060bc0ae04010440e0c2d825c3e1e09060040706381024180101dce057
  | 7, 1, 6 => 0x780483002038900ae0409060044a12015c08180122c0e0c04b810302b0101c1809702060163c038300ae04090e0040706025c08120c01c18ef02b8102418060b85e0970f810300b0101c18e04058080e0c1f825c46120c01c182f02b81024180101c0200702048300203bb80ae5409060040712015c3c120c0080eed02b8102418011d418097
  | 7, 1, 7 => 0xf0483002310300ae04090602c4306025c08120c12c182e02bbd824180101c180570204830027a8400ae04093d0040706015c08120c0080e0c79b8103002060b8b60971186004070616c0ae120c0080e0c79015c0812788080e0c02b8601602038300c0570204830025109000e040901c182f1f025c0812268080e2402b81024180101c48517
  | 7, 1, 8 => 0x678483002038300ae04093e8300203831c3c120c0080e2404b8ec300b0101c18057020489607060f80ae0409008920712015df2120c0080e2402b8108c18038305e0570f0483002038309ce5009060040c17015d140409008182e1f38100407060f8b609745010c2180101c18e0430860040715015c08120101c18f802b810300203831ee057
  | 7, 1, 9 => 0x20483002063fc0ae1e09060040c0c815c08180101c18fe02b848300203bf418057090602207061800ae5409060040c17015c08120c008ea0c0e381024380101c840571406004070616c0ae040c02c040712025c0818058080e0c273811f802038307c057020483007150bc0ae047d860040706015d80120c0080e2402b9402402038307c057
  | 7, 1, 10 => 0x1d86016020383012e0409134040c17015c0818059b40e0c3d3bc02418010305c0572a0480407060f80ae0409404040706015c081822008181002b8003c0b0101c18096020483002061a00ae040c0080e2a2d815c085e0101c183f02b878240203830fe3e7090602207098300ae1e090600407061f9c6412010305c3e02b81025000101c18057
  | 7, 1, 11 => 0x202c0407061fc7ce0405809440706025c080b010440e0c04b81130180101c187f70202c0407064140ae0409060040706411c0812508084c0c04b8c82418038305e0570906004072a8300ae044c01c182f1f015c081805808181902b81025030101c18097020483016219080ae0409060040721015c08120c008be4f02b81204180101c18057
  | 7, 1, 12 => 0x20483002848300ae040900a100c83815c24180101e0c0c02b81024180117c204e7020608802038900ae0409060b25817015c08980c0080e0c02b811120b0881c1805702048da4903830f4e0409060040c3a015c081201288183e0038783007060bcb6057020600e0c17a700aef0090080e0c1f015c081201128183e02b87882180101c18057
  | 7, 1, 13 => 0x204972071f8bc0ae0488860040706015c24180101c191002b87824180101e1e05702048b2072c0f80ae0409060050e08015e1a120c0080e0c02b8782418010305c0970202c04071303012e0409008920c17015c08120c008190c02b8c8300203830b60570202c04070601616e0409060040785015c08120c0084c2a02b8102418038305ea47
  | 7, 1, 14 => 0x2048046a0383012e0409060040c3a025c085e0c0080e2402b81024181e01c187b7090600407121800ae040906004a233031d1450090600407063810300b010305c097118601602038300ae040c0080e0c2da91c09140c0080e0c02b8782402038307c0970244c3002038300ae0409060040721025c24180101c191202ba2808120c12c0e0c7
  | 7, 1, 15 => 0xf0493607060f80ae048c95c040706015c3c120c0440e2402b8123018038305e0574515024180101c18e048b82c040706015c08120c0080e243db81024022f8407c0570f1183002038300af1609060040c17015d143209060040c1738101602038307c0970204a2a02038300ae045c8080e3f2d815c24180101c262402b81130180101c18097
  | 7, 2, 0 => 0x204830023a8900ae040906004078e815c08123e8080e2404b8483002038180a3d745010244d0101c18e8a02048300225031c2418014700e0c02b8103044010305c057140601602038300ae040946c042606015c08120c0080e2442b811420b0101c180970f0483002038a80ae040c468040706015c08122b8080e1002b81024380103020057
  | 7, 2, 1 => 0x20480e24178f80ae1e4c0080e0c1f015c08120c01c191f02ba2808120c1640e58702060048b038900ae040c0ac040712015c08121c0080e2402b81024b92581c7e057090600407030fc0ae04220080e0c1f015c08120c20004071238102418120b85e0570202c04071f8900ae040c02c040715015c08120c008191e02b87824180101c18647
  | 7, 2, 2 => 0x2048300203a5448e120c008260c17015c3c120881c4c0c02b810241801032420570f0600407062700ae0409060040c0c8f5c0818010905c5b02b878300b038305e057021783002060b80ae8a02048044903831c08120c0080e243fb81024021303240057020483002039d818e0409060040117015c2418010305c6002b8782411038300a097
  | 7, 2, 3 => 0x2048ae07060bc0ae0492060040706015c24020384c183e02b88c2418038905e057020080e241f16c0ae042f0080e0c1f015c24180101c192302b8102418010305c7b7190601602038300ae1e09060040706291c08410c1b404070638108c180117c20057020480407008f80ae120101c183e30015c08120c058862402b81024180148818057
  | 7, 2, 4 => 0x24a03002038900ae04090080e0c3f825c3c120881c183e02b81024b9011287e05702049720203ab80af2709060040706015c08120c0f00e0c04b81016021801c180570206016020383148e0409060040c17215e4c120c0080e0c02b8102402038307c7b70f0497202038fc0ae8a0204830022f841c09250c008182e02b8782418088305c057
  | 7, 2, 5 => 0x20480407060f9bee040c1b51607061e9c08120c200040c173810160203cb4180570202c040c1f8b80ae045c82c04071f815c08120101c183e42bbd824180101c48057960483002098300ae120c0080e0c03025c08120c008192b003810247d010305c097024a83002038300ae230c0080e242d815c080b0101c182404b81030020383252057
  | 7, 2, 6 => 0x20483007558bc7af3209060040706015c08120c0080f3102b81024800101c183e702048182e178f80ae0409060053006015d14040c1100407063810c218038305e0570204a5e180101c18e040c009160c17015c081815808182e02b81024023a8307c057020487002060b80ae0409284782606015c080b2c8080e0c04b8103002038325c057
  | 7, 2, 7 => 0x20480407061fe16e04010305c3e2d815c3c129a0080e0c02b8101602038900a097020480407061fc7ce8a020483007120bdc08120c0092a0c173848300203830340570225c9a02038300ae0409060040c0c815c08940c0080e0c04b810048b038307c057020483002998300ae04158080e0c1f015c0812508084c2402b8102418010305c7f7
  | 7, 2, 8 => 0x9c8483002038300ae04094e0040706015d14040c0080e242dba28085e0c0080e0c7020482c43060f80ae0409060040710015c3c120c0080f3702b81025360101c180570f0483002120b80ae040906004079a815d140409060040700ba2824180101c186070204804074a8307ce0409020040706015c08ec058080e0c02b810300203aacb63d7
  | 7, 2, 9 => 0x206004070616cf0e045195c040706015c08120c0080e240e3a283c120c0440e0c70204830833a8300ae120c0080e0c0d025c08120c008181904b810300b010905c057020483002038a8f6e045c82c040706025c080b0101c18059db8782402038907c057090600407064e80ae0409008280706015c08120c01c182f3c3a2824180101c260c7
  | 7, 2, 10 => 0x450102418060b85ee040c01c182f2d825d1404058080e0c1fb8102418014fc20057450102418011d418e040906004079f015c3c122b8080e0c02b81024180101c40097020480407060f812e04090440e0c9e815c0812448440e0c04b8101602038907c057020480407060f9e6e044c060040712015c08460c008ea0c02b81024180101c193c7
  | 7, 2, 11 => 0x204a8202038300ae120c0080e0c14815d14040c008182e2db811725e0101c7e057090602207060180ae8a020480e0c178f9c08460c0080e0c02b88c24180101c18097021003002038300ae047d8080e0c1f015d14040c0091607063a280818158080e0c70202c040c1701412e8a02048700203831c4618058080e2402b81030020383280057
  | 7, 2, 12 => 0x4507824180101c48e0409060040c17071c08120c0080f4702b940300203830b6057450100407060f8b6e0409060040712519c08120c5140f4402b8c82418060b85e0570f048300203aac7ae040906004070650dc3c12010305c3e02ba2a84120c0080e0c7020483002210b80ae8a02048301621831c08120c0080e2a02b810304b03830b6057
  | 7, 2, 13 => 0x868483002060b80ae04090080e0c1f071c50120c0080e0c04b8102418015281805719060040c1716c0ae0423060040706025c24180101c194902b810300b0101d563d7000101002038300ac044c0080e0c3f8f9c08125c8080e3f42b8101602060b87c0570204830830383012e04090080e0ca4015c08980c008182e02b8102402039087c057
  | 7, 2, 14 => 0x2048303c038900ae000f048220706025808120c01c194b3d381070720101c180570204a3602038fc0ae1e090600407061e1c3e0409060040712381024180101c54097090600407060a412e0405858040706025ca8180101c185b02ba280818058080e2470204830a2060bc00e04091340e0c17815c08120c128182f02b81024380101c182d7
  | 7, 2, 15 => 0xf81024020881c18e040953c040706025c08120c008601002b81024180101c194e70f0483007060bc12e8a02049420213031c0812508084c2a02b8102449038305e05702060160203830f0e120c0080e0612015c08120c0080f4d02b810300251030b60070253024180101c18ef00c0080e0c2d815c081801128185b02b8122202038307c057
  | 7, 3, 0 => 0xf06004070616c12e00020ac040706025808180101c189c04b810044903830b60570202c04070616012e040c02c0e0c17825c08120881ea20c02bd4024180101c180571904830020383012e040c1640e582d815c08980101c183e04b8e824180101c180570007c080b0101c18c04090600407958f5c24182c8080e0602b810241801030204e7
  | 7, 3, 1 => 0x20487807130300ae8a0f0480407060f9d14040906004072138484e180101c180570202d5e02038300af5609060040706015c08120c20c0e0c0e381025550101c18057022503002038900ae0409060be1017815d52120c0080e0c02b8101602aa01c180970954c3002038300ae04090600407a9015c76120c0080e2402ba283c120c008182e7
  | 7, 3, 2 => 0x450101602038307ce040c55c040712015d14044c06004070638102418010400a4e71d04830020383012e1f020483002060b9c08180592c0e0c02b81030022f840b6057020497202038fc12e040906004073c815c09180c0080e0c02b810251b0101c1809745010300b010305ce0409060964a06015c08120c0080e2427380008120c008323d6
  | 7, 3, 3 => 0x204804110389012e04090f00e0c1f015c08120101c7f5c02b810240203832b6057020480407065680ae04090600407121f9c08120c008322402b8483002060185c0571d84830020389012e1f020480407060f9c08182201c182f02b81024183681c487a7ac8483002038300ae0409060040706561c08120c0f0182e02b940300b0101c18057
  | 7, 3, 4 => 0x2a0601602038300ae040957c040706015c0812448440e2402b8782418011281805702060880203830f0e04058080e3f08015c08120c01c195e02b811d80b0101c48057020483017039600ae120101c18061f015c08122b808ea0c02b800080b0101c48096190601602060b80ae048c860047506015c08120c00aba07063810240203890fe3e7
  | 7, 3, 5 => 0x20600e241796c0ae001d82c0407060258085e0c01c182f02b8112818010305c0570f048c6020383012e0409060040cb1d89c08410c0080e2402bc982418010305c0571d84804110383012e3b09060040c17015c08120c01c022f02b810c2180101c187b7020480407b0b500ae04090600407b0015c3c120c009440c003878244d0101c18057
  | 7, 3, 6 => 0x20483002120b812e1e09008920706015c08120c5980e0c02b8112802038307c057020483007060bcf6f6509060040703015c08894a0440e0c02b8102418010305c4e71d8480407060f80ae040c02c04a206001c3c120c008440c02b8483007098305e057780601602038300ae040c02c044a06015e4e120c008182e02b848300203832c8057
  | 7, 3, 7 => 0x102418038305e857020480407120f812e04090080e0cb4815c080b6e8080e0c04b810300b2c81cb00570c0080e130616c0ae04090080e0c1f139c080b0101c182f04b81024180101ed005702048300203d9c0ae040c0080e012d815c300203830b66002b848300203831b0057
  | 8, 0, 0 => 0x2060040706090b60580204830020390c18098020480407060407c0580f0483002038300a00802048300203830020580204830022f81c184e802048300203db018058020483059038305e0580f0483002038307c05802048300203832d6058020483002060405c05802048300203831a8058020483007060905e058025a824180101c18058020480407060bc7c0580206016020389818058
  | 8, 0, 1 => 0x204ada180101c18058020601602038300a00802060b20203830b60580022808120c0080e247020483002038905c0580204830c40101c180580f04942180101c1805802060da024581c18058020601602038307c0580225c24180101c4805802049c418010305c0580001024180101d563d70204830028701c180586287824180101c1805802048300203a6818058000102402060b87c057
  | 8, 0, 2 => 0x4501024180101c182f80228c24180101c180980f5c424180101c1805802048300203831aa058020497218038305e05802048fa180101c48058025c024180101c180580204830020658c5c05802048045f038307c0580204830450101c180580001024180101c1878702048300203832de05802048300203aac4805802048300203db81805802284300b0101c180580204830022f8305c058
  | 8, 0, 3 => 0x204912180101c18098020483002038900acc80204831720101c180584501024180101c181080204830170101c180580225c2418010305c0580246424180101c4805802048306d0101c1809802048309b0101c180580204830025101c02058022e4300203830b605802118300203830200580206004070616c0a7a8000102418038305e09702048306d012880e0c85a07824180101c18058
  | 8, 0, 4 => 0x25cc2418010305c0580f04830590101c180580228c24180101c18008020483002558305c05802048300255830320580014024180101c180570022808120101c183e7020483002038307e098020480407060b87c0580225c2402038307c0580204830800101c180580f048300203830480580001024182581c18057020483002038327a0580022808120c008182e700010300203830b6097
  | 8, 0, 5 => 0x20483002bb81c180580204830020396020058020483002bb01c1805802048300203832ea05802048fa02038307c0580015024180101c180570206016590101c180584501024180117c0e0c8025d024180101c18058020480407558307c05802048300203a5418058000c82418010305c0570204972182581c1805802048fa18010305c058020601602038304805802048300203830fe058
  | 8, 0, 6 => 0x204942180101c187b802048300203832f4058024642402038307c0580f04972180101c180580225c24184181c18058020483016038305e058020483002038910e05800010241801288180070204831450101c4805800010244d0101c18057024642418010305c0580f0483002038300c058003c024180101c180570001024180112818057025e424180101c18058025e024180101c18058
  | 8, 0, 7 => 0x2048300203832fc0580204830020383296058022e4300b0101c180584501024180101c182e8450102418015f40e0c802048300203832f8058025ec24180101c180980007824180101c18097020601602038300a7a80204830020383084058450112e120c0080e0c80001024022481c18057020602c0203830b605802049721801128180580204830160101c187880001024182c81cb0057
  | 8, 0, 8 => 0xb287824180101c1805802048300203e041805802048300203d44180580204912180881c180580001024180117c2005702048300203831d00584501024180101d560c80204b00180101c1805800010300b0101c1809702048300203830fe3e80204830025101c180980204830020881c18098020483002038320a0580204830020390c48058450102418038305e05802048300203832fe058
  | 8, 0, 9 => 0x4501232120c0080e0c8020483007060bf0c0580261424180101c18058020483002039281805802048300203cfc180580204831840101c18058020483002038312c0580204830020383132058020483002038319a05802060040706160b6058190483002038305c0580204b06180101c180580204830020389818098020483002038330405845010247d0c0080e0c845010300203830b6058
  | 8, 0, 10 => 0x10300203890b60570204912180101c4805802048300203831600580204942180101c180980001024180101c0205700048300203830c00570f04830160101c180580204831870101c1805802048306d0101c48058020483002218305c0580204a2e180101c180580204830024401c18058000102418038905e057020483002038307c0980228c24180101c480580204830025101c18008
  | 8, 0, 11 => 0x25c424180101c180980001024180101c188570204830024d0305c0584507824180101c18058022e4bc180101c180580204830022f81c200580222528180101c180580007824180881c18057020480407060f9a8058020483002038fc48058020480508038307c0580001024180101c187b70206016160101c18058020483002038900a3d80004830020384c18057020480407218307c058
  | 8, 0, 12 => 0x228c2402038307c058020483002038318e05802060160203830b00580001024380101c1805702048300203831c8058000102418400080e0c745010300b0101c18058000102418060b85e057022603002038307c058000101602038307e057020483007060405e058020600407060bcb605802048314f0101c18058000102418011d41805700010247d0101c180970228c2418010305c058
  | 8, 0, 13 => 0x204a36180101c180580225c24570101c180580225c24180101c200580204830020383048098020483002060b80a3d80001024180101d2a0c7024652e180101c1805802048da02038307c058000103002060b8b6057020491218010305c0580204830021801c1805802060040706040b60580001024180101c187f7000102407060bc7c05702048306d010305c0580204972180101c18858
  | 8, 0, 14 => 0x20480407060fc7c058020602c440101c18058025ec24180101c480580007824180101c480570204830590101c18098020480407060f80a3d8020483002038331005802048305f038305e05802048300203cb418058000100407060f8b6057020483002060fc5c058020491202038307c0580226024180101c180580204972180101c7e0584501024180101c860c80001024180b10c18057
  | 8, 0, 15 => 0x225c2418038305e058020483002039d4180584501146120c0080e0c80f04830630101c18058020483002038984805802049d8180101c18058020483002038900a098020493602038307c05800010300b0101c48057020483002038324005802060045f03830b60580204830025101c480580204830020881c480580262824180101c180580204830021303020058020483007060bc0b898
  | 8, 1, 0 => 0xf0483002038302005802048041103898180584501024180101edc0c8020601602038305e058450102418368080e0c8000101602038300a097020480407061fc7c058020480411038300a09802048300203e34180580022808120c01c182f70204b18180101c180580204972180101c18098020483007060b85e058020483002060400a0080262c24180101c180580001024a10109818057
  | 8, 1, 1 => 0x2048300203b34480580001024180101c8405702048fa18038305e0580204830160390c180580204942181e01c18058020483002038900a00802048300203832b80580022808180101c185b70204830a70101c180584501024890c0080e0c8020600407060b8b6058020483007558305e058020483002038907c058025ec2418010305c058000782418010305c057025ec24180101c187e8
  | 8, 1, 2 => 0x204804a2038307c058020480411038307c0580204830570101c18058020483002060b80a0980001024180101c181c702060040755830b60580204942180101c48058020482c380101c1805800010300b010305c0574501024180101c183f80206016020383020058020483002510305c058020483002088305c05802048318e0101c18058025ec2402038307c058000782402038307c057
  | 8, 1, 3 => 0x204912180101c18a480264424180101c18058450102418400080e0c8020480407130307c058020483002038320e0580204830024401c480580264024180101c18058024642418038305e058020480407060f80a0980f04830022f81c180580204b1e180101c180580204830020383054058020483002130305c058021f4300203830b6058000101602038307c0570001130180101c18057
  | 8, 1, 4 => 0xf25c24180101c180580265024180101c18058020480407060f80b0b80264c24180101c180580204830160101c18098020483002060b9320580f0483002038300a21802048300203833240580225d46180101c18058020483002060b80a0080204942020389818058020483002060b87c05802048300203830b80580204830024701c18058025c424180101c480580206016022f81c18058
  | 8, 1, 5 => 0x204830590101c480580f048300203aac18058002280818058080e0c7020601602038305c058450102418012880e0c8450102418010440e0c8020497202038307e058020494202038307c05802048300203831d605802048300203d841805845012f6120c0080e0c8002283c120c0080e0c70f0483002038305c058020483002aa01c18058020494218010305c058020480407060f80a008
  | 8, 1, 6 => 0x20483002038330c05802060160203aac18058020483002aa01c180980204b2e180101c180589607824180101c18058020483002cb01c180584501024180101c4c0c8025c42418010305c0580001024181e01c1805702048300203830b00980210424180101c1805802048300203998180580264c24180101c180980f048fa180101c180580007c08120c0080e0c70204b2a180101c18058
  | 8, 1, 7 => 0x20483002060905c0580204972180101c48058020483002038900a7a8000ec24180101c180574501024180101c183e802048300203e681805802048300203e641805802048300203831c20580f46424180101c180580204830bf0101c180580266024180101c18058025c42402038307c058021f4300b0101c180580204830af0101c180580204830160101c84058000483002038300c057
  | 8, 1, 8 => 0x20483002038fc20058020483002038333805802049d8180101c480584501024a10c0080e0c80204942180101c54058020483059010305c0580211824180101c18058020480407060907c0580001024180101c4809702048300203831780580204830020383256058020483002038400a3d80001024180101c184e702060040721830b60584501024180101c198280266c24180101c18058
  | 8, 1, 9 => 0x45012e2120c0080e0c80001024890881c1805700000080b0101c1809600010240203830fe3e70001024020881c1809702048304d0101c180580001024180101c187e70228c2418038305e058118483002038304805800010241801030320570262c24180101c48058000ec24180101c180970001024183681c187a702048b202038307c058020483002038316e0580204830dd0101c18058
  | 8, 1, 10 => 0x2060da0203830b6058020483007060bc0a3d802048301601030200580204830022481c18058000103007060bcb6057020491218038305e058020497218010305c0580001082180101c18057cf07824180101c18058020483002060b80a7a8022602402038307c0580204830dd0101c1809802049c4180101c180580267424180101c18058020483002038305e09802048306d038305e058
  | 8, 1, 11 => 0x102402038307c09702048300203832c60584501024180101c182480206004070616c0a3d80204831a10101c1805802224300203830b605802048300203aac183d80204830020383340058000102418010305c097020483007060fc5e058020497202038307c0580204830026401c180580008c24180101c1805702048300203830200980267c24180101c18058020480407060f80a7a8
  | 8, 1, 12 => 0x1024180101c540570204830020383032058020483002038334a0580204b48180101c18058000a024180101c18057000108c180101c180570204830022f81c180980001024184181c180570206016020390c1805802048300203833460584501024182c8080e0c8020483002060b80b628020600407060fcb60580268824180101c180580204830160101c480580225c2418011d418058
  | 8, 1, 13 => 0xc824180101c18057000113002038307c057020483016010305c0580f048306d0101c180580228c244d0101c180584501024b90c0080e0c8025cc24180101c1805802048300203ab018058025ec2418038305e058000782418038305e05702048300203891d60580f28c24180101c180580204831a60101c18058021f4302b0101c1805802048300203960480584501024180101c48058
  | 8, 1, 14 => 0x1024180101c18a47020480407060fa0e05802060166d0101c18058020483007060bef4058020483007060bc0a0980f0483002038300a3d8020482c02038307c05800078300203830b6057020480407060f91e0580f04912180101c18058000103002038313805700010300b038305e057020483002038305c0980204830a2038305e05802048300203892880580225c24180101c18098
  | 8, 1, 15 => 0x450102418010305c0580206004070616c0a09802048da022481c180580001024b90101c7e057020601602038300a3d8020483002038315c0580f04830020384c1805802048300203ab01809802224300b0101c180580204830027481c1805802048300203aac180980206004a203830b605802060041103830b6058020483007130305e0580f0483002038307e0580f048300203830c0058
  | 8, 2, 0 => 0x204b50180101c180580225c24180101c181c8020480407b08307c0580246424180101c18098020483007060bc0a00802284c2180101c18058020480407061607c058020483007060bc7c058020483007060bdd0058450102402038307c0580204830380101c1805802060040713030b6058020483002061605c058020601602038307e058020483002038334e05802048fa180101c18098
  | 8, 2, 1 => 0x228c2418368080e0c802284300203830b60580f5ec24180101c18058020483002038310e058000102418010905c0570204831450101c1805802048300203840480580204830027a81c180584501024180b0080e0c80206004070616c0a008020494218038305e058020483002038316a058020600407060f8b605802048305903830b0058020483002038905e0580204b52180101c18058
  | 8, 2, 2 => 0x2048300203eb0180580206016025101c1805802048300203eac180580206016020881c1805802049421801098180580204831030101c180580f0483002038300a09800078300b0101c18057025c42418038305e058026a824180101c180580f04830025101c18058020483002060b9c2058000102402038907c057020483002038309e0580204830022f830200580204830bf010305c058
  | 8, 2, 3 => 0x204830028401c18058020483002060b97c058020601602038300a098020483002060b85e0580001024570101c18057026b424180101c180584501024180101c185880008c24180101c4805702048306d0101c183d80204830022f81c480580f04830020389818058
  | 9, 0, 0 => 0x20483002038300a008020483002038307c0580204830020389818058020483002038300a09800010300b0101c180570204830025101c180580204830020881c18058025ec24180101c180580007824180101c18057020483002038307e058020483002038300a3d800010300203830b60570204912180101c1805802048306d0101c18058000102418038305e0570228c24180101c18058
  | 9, 0, 1 => 0x204830022f81c18058000102402038307c057000102418010305c0570204830020383020058020483002038305e0580001024180101c4805702048300203830b00584501024180101c180580204830160101c180580001024180101c180970204972180101c18058020483002038300a7a80204830590101c180580204830020383048058025c424180101c180580204942180101c18058
  | 9, 0, 2 => 0x204830020390c180580246424180101c1805802048fa180101c1805802048300203aac180580022808120c0080e0c7020483002038305c0580225c24180101c18058
  | 10, 0, 0 => 0x1024180101c18057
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
  | 0, 0 => 0x5d7cdbaebf36feb5e5ffcd797fc7357fc3a94bd39dbdfb276f3ffffffffffffff8001004800440ffffff8020004ffffffa004022facff47d57fd2fea7f87fa9ff0af8f2e57cbcb957e7e617fbf9dc7357fe3b95ff295b5ff056d7f5d7cdbaebf36f8000004800040
  | 0, 1 => 0xda4df46d177d28001004800440facff47d57fd2d6a5a05fa96c05d7cdbaebf36feb5e5ffcd797fc7357fe3b95ff39dbdff276f7ffaca807d56a00fea4a07fa9280c7357fe3b95ff39dbdff276f7ffacff47d57fd28001004800440facff47d57fd2fea5a07fa96c0
  | 0, 2 => 0xefbf7ff7fbdff7ffffff7fffffffffffffffffffffffffffffffffcffe7fdfffbc347465cd3d5dfacff47d57fd2d6a7e05fa9fd05d7cdb86ab02deb5e5fb4d793ffffa807ffea00fffca07fff280aa8f245543c9056a7e017a9f9045345ba2b916f295a5ff05697f
  | 0, 3 => 0x5300b82a802d7ffeffb7ffbbfffffffd7ebcbdffffffb7fffbffffa807ffea00d6a4a05fa9280fffffffffffff8001004800440584cd02c17342ea06587c81970000000028802900000017fbb9d5d7cdbaebf36fa95a5ff85697ffacff47d57fd2fea7f87fa9ff0
  | 0, 4 => 0xffffffd7ebcbdffffffb7fffbf584cd02c17342ea06587c81970df7dffefbf7ff800100480044038ca801c46a00c624200d89080ffffff9c66a04ffffffad8d0a25d7cdbaebf36feb5e5ffcd797fffffffd7ebcbd8001000000400c7357fe3b95ff295b5ff056d7f
  | 0, 5 => 0x5070d1a834346a81819e804062a283245140c9014a1a00328680facff47d57fd28001004800440fffffffffffffffffffffffffffffa807ffea00fea4a07fa9280c7357fe3b95ff39dbdff276f7fc7357fe1315d639dbdfe004462ffffffd563c94ffffffb7adfb2
  | 0, 6 => 0xc2057461115d23883d87220f70df7dffefbf7ff80010048004409745ae4b8d6b991c3c61a72f1d05300b82a802d015a5f805693f3dfa8b9eeea2dc77c278ddf08fffffffd160c94ffffffa32c6a2facff47d57fd2fea7f87fa9ff0da4df46d177d2fa87d87ea1f70
  | 0, 7 => 0xc2057461115d23883d87220f7005300b82a802d015807805600fc7357fe3b95ff0001004000440af8f2e57cbcb957e7e617fbf9dfffffffd77fd6ffffffe804462ffffffffffffffffffffffffff20820010408007ffeffb7ffbbffacff47d57fd2fea7f87fa9ff0
  | 0, 8 => 0xffcffe7fdfffb8001004800440fffedbffffb6ffffeffffffbfffffffffffffffd7e7e65ffbfddfffa807ffea00fffca07fff2800d0c0a068b02943464614d391dc7357fe3b95ff39dbdff276f7fffffffffffffffffda07fff6c0fffedbffffb6ffffeffffffbff
  | 0, 9 => 0xbacba45d46e90d6a5a00fa9680df7dffefbf7ff8001004800440facff47d57fd2fea5a07fa96c0fffffffffffffd7e5a05ffb6c0af8f2e57cbcb957e7e617fbf9d5d7cdbaebf36feb5e5ffcd797ffacff47d57fd2d6a7e05fa9fd0aabf25d563c9456bfe197adf92
  | 0, 10 => 0xfacff47d57fd2fea7f87fa9ff05d7cdbac37346eb5e5fe804062ffffffd7ebcbdeb5f5fb4d7d3fffffff86ab02dffffffb4d793faf8f2e57cbcb957e7e617fbf9dfffa807ffea00fffca07fff280facff47d57fd28001004800440ffffffc3a94bdffffffb276f3f
  | 0, 11 => 0xdf7dffefbf7fffbdfdffef7f7ffffa807ffea00fffca07fff280c7357fe3b95ff46252045894c0c7345be3b916f39dadff276b7f00057f80015ff00035f8000d7fdf7dffefbf7ff8001004800440efbf7ff7fbdff7ffffff7fffff87052e43894b911c3c61272f1d
  | 0, 12 => 0xd0c0a068b02943464614d391d5d7cdbaebf36fc346465cd395daf8f2e57cbcb943474614d3d1dfffffffffffff8001004800440facff45543c90fea7f837a9fb05d7cdbaebf36feb5e5ffcd797ffffa807ffea00fffca07fff28000000028143420000004800040
  | 0, 13 => 0x65b65bb2f996f2d7a7ff15e9ff9a49a44d06690d285800ea1600fffffffffffffd7e7e65ffbfddfacff47d57fd2815907c85644ffacff47d57fd2d6a5a05fa96c0af8f2e57cbcb956a7e017a9f905d7cdbaebf36f94a0a04b282c0a283245140c9056a5a007a9680
  | 0, 14 => 0xfaced07d57b42fea6f87fa9bf0facff47d57fd2c207405c81d505d7cdbaebf36feb5e5ffcd797f5d7cdbaebf36fa95a5ff85697faf8f2e57cbcb9281919a004422faca807d56a00fea4a07fa9280a7b32fd3e8cbd15f9a7837e68ffaca807d56a00d6a4a05fa9280
  | 0, 15 => 0xfffffffffffff815907c85644ffffff47ffffd28001004800440ffffffffffffffea7f87fa9ff000000020101420000004000040fffffffffffff8001004800440af8f2e57cbcb9000100000040038ca801c46a00d6a4a00fa9280fffffffffffff8001004800440
  | 1, 0 => 0x1848800c06200c204000c81000a283245140c901081800220600fffffffffffff80010048004405d7cdbaebf36feb5e5ffcd797faf8f2e57cbcb957e7e617fbf9dffffff9c66a04ffffffa804022c7357fe3b95ff39dbdff276f7f00000000000007ea6f837a9bb0
  | 1, 1 => 0x5000a0288029014006005200ddf7dffefbf7fffbdfdffef7f7fffffff8020004ffffffa0040225d7cdb8c26204eb5e5fac85022fffa807ffea00d7e4a05ffb28000000000000007ffeffb7ffbbfffcffe7fdfffbffe7fe7ffbffd7dfedbbeffb6fef7e7ffddf9ff
  | 1, 2 => 0xffffffffffffffffffffffffffc7357fe3b95ff39d9807276640fffffffffffffc347465cd3d5dffca807fdea00ffe4a07ffb280ffffffd160c94ffffffa004422fffffffffffff814106485244dc7357fe3b95ff39dbdff276f7faf8f2e57cbcb957e7e617fbf9d
  | 1, 3 => 0xfacff47d57fd28001004800440ffca807fdea00d7e4a05ffb28005300b82a802d015a5f805693f00057400015d20003580000d70afbf2fd7ebcbd57ffe797fff9fe7b77ff3f9dff3dfbfff37efff82012441004901081800220600fffa8bfffea2dfffca7ffff28f
  | 1, 4 => 0xffcffe7fdfffbffe7fe7ffbffda283247954fd214a1a04b286c0ffffff8020004ffffffa58d0a2ffcffe7fdfffb8001004800440ffffffffffffffffda07fff6c0fffffffffffffeb5f5ffcd7d7fffffffffffffffffffffffffff5d7cdbaebf36feb5e5ffcd797f
  | 1, 5 => 0xea8f747553dd27ea7f877a9ff03dfa8b9eeea2dc77c278ddf08ffffa8bfffea2dfffca07fff280fffffffffffffb9dbdffa76f7ffffffffffffffb9dbdffa76f7f00000000000007ffeffb7ffbbfffffff8c26204ffffffac85022facff47d57fd2fea7f87fa9ff0
  | 1, 6 => 0x20820010408000420200108080facff47d57fd2fea7f87fa9ff0a7b32fd3e8cbd15f9a7837e68fffffffffffffffffffffffffff0000003c56b420000004d890c000012400004900001000000400fffedbd7eb82dfffeffb7ffbbf10408008042008000000800000
  | 1, 7 => 0xaf8f2e57cbcb957e7e617fbf9da283245140c9014a1a00328680fffffffffffff84212049084c00000000000000015807805600f00000000000007ffeffb7ffbbf5d7cdb82a902deb5e5fb05693fffffffffffffffffffffffffffffffff9060804ffffffa10c0a2
  | 1, 8 => 0xfacff47d57fd2fea7f87fa9ff0ffffffffffffffffffffffffffffffffffffffffffffffffffff7dfedbbeffb6fef7e7ffddf9ff00057f80015ff00035f8000d7f00000028143420000005ffbbddffffff9c66a04ffffffad8d0a2
  | 1, 9 => 0xfffffffd77fd6ffffffffadff205300b82a802d29581fa05602ffffffffffffffc625204d894c038ca801c46a008000000800000fffffffffffff80010048004405d7cdbaebf36feb5e5ffcd797fc7357f82a902d39dbdfb05693fdf7dffefbf7fffbdfdffef7f7f
  | 1, 10 => 0xfffed07fffb42fffef87fffbf0af8f2e57cbcb957e7e617fbf9d0000000000000462420058908005300b82a802d015807805600ffacff47d57fd28001004800440ffffffdd66e94ffffffafad6a200057f80015ff00035f8000d7fc7357fe3b95ff39dbdff276f7f
  | 1, 11 => 0xfffffffffffff815907c85644f05300b82a802d015807805600fffcffe7fdfffbd7e7e65ffbfddc7357fc3a94bd39dbdfa0044225d7cdbaebf36feb5e5ffcd797fffffffd7ebcbdffffffb7fffbffffffffffffff801901c804442c7357fc12049439dbdfa224622
  | 1, 12 => 0x38ca801c46a00c624200d89080fffffffffffff8001004800440fffa807ffea00fffca07fff280000000000000014a0a0032828000000000000007ffeffb7ffbbffacff47d57fd2fea7f87fa9ff0a283245140c9014a1a00328680ffffff82a802dffffffa05602f
  | 1, 13 => 0x5070d1a834346a81819e80406238ca801c46a00c204000c81000c7357fe3b95ff39dbdff276f7ffacff47d57fd2fea7f87fa9ff038ca801c46a00c624200d89080ffffff8020004ffffffa004022fffffffffffffd6a7e05fa9fd05040d02814342a800186800060
  | 1, 14 => 0x57f80015ff0003580000d70ffffffdfefebdffffffbffffbfdf7dffefbf7ffeb5f5ffcd7d7ffacff47d57fd2fea7f87fa9ff0fffffffffffff815907c85644f38ca803c56b42c624204d890c0facff47d57fd2fea7f87fa9ff0ffffffd7ebcbdffffffa004422
  | 1, 15 => 0xa283245140c9014a1a0032868000057e00015fb00035e0000d7d5d7cdb8423004eb5e5fb485932fffa8a7ffea29fffca67fff28dfffa8bfffea2dfffca7ffff28f00000000000007ffeffb7ffbbfffffff9462804ffffffa58d0a205300b82a802d015807805600f
  | 2, 0 => 0x5300b82a802d015807805600f5d7cdb86ab02deb5e5fa004022facff47d57fd2b883d87a20f70fffffffffffff800107c80044ffaced07d57b42fea6f87fa9bf0fffa807ffea00fffca07fff280facff47d57fd2fea7f87fa9ff0facff47d57fd2fea7f87fa9ff0
  | 2, 1 => 0xc7357fe3b95ff39dbdff276f7fdf7dffefbf7fffbdfdffef7f7fffffffd160c94ffffffa32c6a2a283245140c9014a1a0032868005300b82a802d0000000000000c7357fe3b95ff39dbdff276f7f5d7cdbaebf36feb5e5ffcd797f5d7cdbaebf36feb5e5ffcd797f
  | 2, 2 => 0xffcffe7fdfffbffe7fe7ffbffdffffffd160c94ffffffa32c6a2facff47d57fd2fea7f87fa9ff0fffa807ffea00fffcb9ffff2a2fffa807ffea00fffca7ffff28f00000028143420000004800040fffa8bfffea2dfffca7ffff28fffffffd7ebcbdb9dbdfb276f3f
  | 2, 3 => 0x5070d1a834346a81819e804062a283245140c9014a1a00328680c7357fe3b95ff39dbdff276f7fdf7dffc7ab4bdfbdfdfb6f7f3fffffffffffffffffffffffffffffffffffffffffea5a07fa96c0fffedbffffb6ffffeffffffbfffffad1fffeb46fffcb9ffff2e2
  | 2, 4 => 0xffffffd7ebcbdffffffb7fffbfffffffc120494ffffffa224622faca807d56a00fea4a07fa9280fffa807ffea00fffca07fff28045345b82a902d295a5fb05693f5d7cdbaebf36feb5e5ffcd797fa283245140c9014a1a0032868000000000000000000000000000
  | 2, 5 => 0x7fe6fe37fbbbd00057f80015ff0003460000d5dfacff47d57fd2ea07587c81d70fffffffffffffffffffffffffffffffffffffffa95b5ff856d7ffffa81fffea04fffca1ffff282000000000000000025f800093ffaca807d56a00fea4a07fa9280
  | 2, 6 => 0xc7357fe3b95ff39dbdff276f7ffacff47d57fd2fea7e07fa9fd0c7357fe3b95ff39dbdff276f7ffacff47d57fd2fea7f87fa9ff05d7cdbaebf36fef7e7ffddf9ffffffff8020004ffffffa00402238ca801c46a00c624200d890805d7cdbaebf36feb5e5ffcd797f
  | 2, 7 => 0xdf7dffefbf7ffb9dbdffa76f7fc7357fe3b95ff3dfbfff37efff00300180200040018018004002fffffffffffff8001004800440c2057461115d200010040004400000007954fd20000004b286c0ffffff8824204ffffffa804022facff47d57fd2fea7ffffa9fff
  | 2, 8 => 0xc7357fe3b95ff39dbdff276f7ffffffffffffffc625204d894c0bfcfae5fcfeb9d7e7e61ffbf9d288a0014428004624200589080fffffffffffff8001004800440ffffff8020004ffffffb7ffbbffacff47d57fd2febff9ffadff200057f80015ff00035f8000d7f
  | 2, 9 => 0xfacfa47d57e90fea7e07fa9f9000000000000003cb8b9a32c2a238ca801c46a00c624200d8908000000000000007ffef837ffbb00000000000000281819a0040225d7cdbaebf36feb5e5ffcd797fc7357fc12149439dbdfb224f3205300b82a802d0158000056000
  | 2, 10 => 0xbfca805fcea00d7e4a01ffb280ffffff8020004ffffffa004022facff47d57fd2fea7f87fa9ff0fffffffffffffeb5f5ffcd7d7fffffffd7ebcbdffffffb7fffbfc7357fe3b95ff39dbdff276f7f5d4cda2e9f36beb465e7cd397dffffff8020494ffffffa004422
  | 2, 11 => 0xfacff47d57fd2fea7f87fa9ff05070d1a834346a81819e80406200000000000007bdedfb6f7b3f0000000000000000000000000005300b82a802d015807805600f05300b82a802d015807805600fffffff8020004ffffffa32c2a2fffffffffffff8001004800440
  | 2, 12 => 0xc7357fe3b95ff295b5ff056d7faf8f2e57cbcb957e7e617fbf9dfffffff7fbdfffffffff7fffff0000002a9c36b000000485204dfffffffffffff94a1a04b286c0a283245140c900001000000400c7357fe3b95ff39dbdff276f7f38ca801c46a00c624200d89080
  | 2, 13 => 0x25f800093f00000000000006b5e5fb4d793fffffffffffffffffffffffffff5d7c8a2ebf229eb5e467cd791d00012400004900001000000400fffff47ffffd2fffff87fffff005300b82a802d014006005200dc7357fe3b95ff39dbdff276f7f
  | 2, 14 => 0xffffffffffffffbdfdffef7f7fcf3d7fe7bb5ff7bdfdff6f7f7fc7057e63995fb39c3de7272f7dffffa47fffe90ffffe07ffff90fffba47ffee90fffda07fff680efbf7ff7fbdff7ffffff7fffffffffae7fffeb9ffffe67ffff9dffffffffffffffffffffffffff
  | 2, 15 => 0x5180001460000198000062c7357fe3b95ff3883d87220f70000000000000057e6e617fbb9dc7357463b95d239dbd87276f70fffff47ffffd2fffff87fffff0403051a030146281819e004062ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0xffffffffffffffffffffffffff5070d1a834346a81819e804062fffedbffffb6ffffca07fff2c0ffffffffffffffffffffffffffffcffe7fdfffbfea7f87fa9ff0000000000000039dadfb276b3f5d7cdbaebf36feb5c007cd7040ffffffffffffffffffffffffff
  | 3, 1 => 0xffffffffffffffea7f87fa9ff0ffffffffffffffffffffffffff5d7cd02ebf342eb5e587cd7970fffffffffffffffffffffffffffffa807ffea00fffca07fff280ffffffffffffffffffffffffff5070d1a834346800000480004000000b800002d000007800000f
  | 3, 2 => 0xffffffffffffffea7f87fa9ff0fffffffffffffeb5f5ffcd7d7ffffffffffffffffffffffffffffffe8a7fffa29fffee67fffb9dfffff47ffffd2fffda07fff6c000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 3 => 0xfffed07fffb42fffef87fffbf0ffffffffffebdfffffffffffbffffffffffffffffffe67ffffddfffffffffffffb883d87a20f70ffffae7fffeb9ffffe67ffff9defbf7ff7fbdff39dbdff276f7ffffffffffffffea07587c81d70fffffe7fffffbfffffe7fffffd
  | 3, 4 => 0xfffffffffffff91c3c65a72f5def8f7e77dbdfb7fe7fe77fbffd40045020111422802587000970fffffffffffffffe7fe7ffbffdc7357fe3b95ff11c3c65272f5dffffffffffffffffffffffffffefbf7ff7fbdff57e7e657fbfddc7352e63b94b939dbc67276f1d
  | 3, 5 => 0xffffae7fffeb9fffda07fff6804d3c5ba6bb16f6b5e5ff4d797f5d7cdbaebf36fea06587c81970ffffffffffffffffff87fffff0ffcffe7fdfffbffe7fe7ffbffdffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc6cc9063f327e316157cc787bc31036818001818c9ca8030704fffffffffffff0000000000000ffffff8000000ffffff8000000f0003078000c0fc00007f000700f8f0e07c3c3803e7e600f9f8cc31036e1b80df00000070060730c6cc9063f3270000000000000
  | 0, 1 => 0xc00cf060033c00000000000000f0003078000c000000000000000c6cc90603320e3161500c1808c31036e1b80df18c9caf236777f000007800000fc00007f00000c31036e1800d818c9ca8030704f00ff07803fc00000000000000f0003078000c0fc00007f00000
  | 0, 2 => 0xf8f0e07fbc3f03e7e670fffff0fefcf07fff3fe3f7f77cffffffc0ff87e03fe003060400c1808000fc00003f000007e00001f800c6cc90603020e3161500c1808fff0007ffc000fff8007ffe000000f000003c000007e00001f8000000000380070000007006073
  | 0, 3 => 0xff00f87fc03ffffffffffffffffffff87c3c38ffffff80f9f8cfff0007ffc0000000000000000fff036fffc0df0000000000000039cc681c3318e0ee12fc3987400000007fc03f0000007ffffff0c6cc9063f3270000007006073f00ff07803fc0fc07f87f01ff0
  | 0, 4 => 0xfc6ff90603c20ff17fd00c1f88000cc00003300e006107c018700f6ccf07bf33f00000000000003cefc91e47f20e736350dc9888ffffff9e47f20ffffff8dc98880c6cc9063f327e3161500c1808ffffff87c3c380000000000000c0003060380c70000007006073
  | 0, 5 => 0xf070f1f83c3c7fc1819ff06073f39336f9c0cd81ce9ea8338784000fc00003f000000000000000fff036fffc0dffff8007ffe073fff0007ffc000fc00007f00000c0003060380c71801c87206773c31036e0000c018c9ca8000000ffffff8003c00ffffff8001f80
  | 0, 6 => 0xcce03966440e01b31cd72c8778cc6cf9663f3e700000000000003360c71984318e4d1d30d307040fffcf87fff3f03ffff80fffff331fc699bbf1fe4ce328d37887fffffff9c0cd8ffffff8338784f00ff00003f00fc07f87c01ff0c00cf060033c0f807d87e01f70
  | 0, 7 => 0xc0003060000c01801c872007700ff00f87fc03f03f80780fe00fc31036e1b80df00000000000000c0f080603c200307e400c1f88fffffff803fc0ffffff8000000ffffffffc3ff8ffffff80f9f8c3083001840c00fffffffffffff000fc00003f00e007f07c01ff0
  | 0, 8 => 0xfc0ff87e03fe00000000000000fff0007ffc007fff8007ffe0730fefcf07fff3f03e7e600f9f8c0fe00007fc000e3f0007cfe0000c0c08060302003060400c180803000601b801f00c1c27036777fff036fffc0dffff8007ffe000f000007838007fc00007f06073
  | 0, 9 => 0xffffffffc7ff8ffffff8ff9f8ccf7cffe7bf3ff0000000000000f00ff07803fc0fc00007f00000fff036fffc0df03e00000f8000030f060183c1800c7e20031f84000cc0003b307e006107c07873f00ff07803fc00007e00001f80007f01803fc07001fe18007f83
  | 0, 10 => 0xf0003078000c0fc01c87f007700c6cc90003300e316150000000ffffff87c3c38e3161500c1808ffffff8603020ffffff80c1808000f000003c000007e00001f80f000007838000fc00007f06000fceff97e47fe00000000000000ffffff8180018ffffff8030704
  | 0, 11 => 0xcf7cffe7bf3fffbdfdffef7f7ff3100079b8000fcc8007f36000c31036e1b80dfe736350dc9888c3100061b800718c8007236073000fff8003fff0007ff8001fffc31cf6e1bb3df0000000000000cf9f3ee7fbcff1befeef2fffff030006018001800c1c20030704
  | 0, 12 => 0xfc1c38fe030e01f0e0c83c18080c6cc9063f32703060400c18080f8f0e07c3c3803060400c1808ffffff87fff3f0000000000000f00ff00003c00fc07f80001f800c6cc90603320e316157cc1878fc60007e3c000ff10007fc6000000000783c3c70000007f06073
  | 0, 13 => 0x3083001878c07042020710e0f3cf7cffe7873f8fbdfdf8ef1f0cfffffffffffff03e7e600f9f8cf00ff07803fc003f80780fe00ff00ff07803fc000000000000000f8f0e07c3c380007e00001f800c6cc9063f3271ce9ea8338784f39336f9c0cd8ffffff8ff9f8c
  | 0, 14 => 0xf000007800000fc00007f00070f00ff07803fc000060000018000c6000063c007e310007cc6073000cc0003b30700000070060730f8f0e07c3c38fc1819ff060730000000000000e000007c00000fc63397e3cce71f11ed03c678bf0000078000000000000000000
  | 0, 15 => 0xfffffffffffff03f80780fe00ffffff07ffffc00000000000000ffffffffffffffc07f87f01ff000000060380c70000007206073fc6ff97e3ffe700000000000000f8f0e07c3c3800000000000003cefc91e47f20ffffff8ff9f8c0fefcf07fff3f0000000000000
  | 1, 0 => 0xc6cc90607320e316150cc1808f39336f9c0cd818c9ca8230704f31ff6f9bbfdf00000000000000c0cc8063b327e306147cc787b0f800607c001803e1c200f8704ffffff9e47f20ffffff8000000c31036e1b80df18c80072360730000000000000fc07f87f01ff0
  | 1, 1 => 0xf800e07c003803e00600f800cc31cf6e1bb3dff8cfdafe37f77ffffff81c0018ffffff80380040c6cc90607320e316150cc1808fff0007ffc00003e00000f80000000000000000fffffffffffffff8ffe7fc3ff8ffe7fe7ff9ffc3cefc91e7ff27e736357dcf8fb
  | 1, 2 => 0xfff036fffc0dffff9cafffe777c31036e1b80df18c8007236000fffffffffffff03060400c1808ff80007fc0000ffe0007ff8000fffffff9c0cd8ffffff8000000fffffffffffff03e00600f800c00000000380070001c070067730f8fcf07c3f3803e7f700f9f8c
  | 1, 3 => 0xf39ff6f9c3fd80000000000000ff80007fc000003e00000f80000ff00f87fc03f03ffff80fffff000ff00003fc00007f80001ff00fff0f87ffc3f03ffe780fff8ff39336f9f8cdf1ce9eaf33e7f7c31036e1800d818c9ca8230704fff00ffffc03ffff807fffe00f
  | 1, 4 => 0xf8fce07c3f38e3e7f67cf9ffcf39336f9fcfdf1ce9eaff3e7f7ffffff8000000ffffff8dc9888ff8ffe7fc3ff80000000000000ffffffffffffffff8007ffe000fffffffffffffe316157cc787bfc6ff97e3ffe7ff17fd7fc7ffb0c6cc9063f327e310007cc6073
  | 1, 5 => 0xc00f306003cc01807e87201ff03fffcf9ffff3fe7fe378dff88ffff00ffffc03ffff8007ffe000f31ff6f9bbfdf18c9caf236777fffffffffffff18c9caf2367770000000000000ff17fd7fc7ffbffffff8607320ffffff8cc1808f00ff07803fc0fc06107f01870
  | 1, 6 => 0x3083001840c000420200108080c00ff06003fc0f807f87e01ff0fff33ffffccff1ff9ef83fe78ffffffffffffffffffff80f9f8c0000007e7ffe70000007fcf8fb000fff8003ff80007ff8001f8cfffcc907c3020fffe1500f98083060c11804300e410110d00000
  | 1, 7 => 0xff9f3effc3cf81fefee83f9f8c03830601c0c1800e1e20038784fffffffffffff0420200108080000000000000003f80780fe00f0000000000000e3f7f77cfffff0c6cc90000000e316150000000f31ff6f9bbfdffccffaff37ff7ffffff9840c00ffffff8108080
  | 1, 8 => 0xf01030f8000c01c08088300000f00f307803cc0fc07e87f01ff0ffffffffc3ff8fffffffff9ffc0c6fc9063ff27e317f57cc7ffb0cefc9067ff27e336357ccf8fb000ff68003fdf0007fa8001ff7000000783c3c70000007ffffffffffff9803f00ffffff8d01880
  | 1, 9 => 0xfffffff803fc0ffffff8001f800ff00f87fc03ffff81ffffe07ffffffffffffffe736350dc98883cefc91e47f200000000000000fffffffffffff00e80280380040c6cc9063f32703060470c787bc31036800000018c9ca80000000f6ccf07bf33fe3d7d77cf7f7f
  | 1, 10 => 0xfff0007ffc000fff8007ffe0700f9f0e87c3c3803efe680f9f8c0000000000000e736350dc988803100681b801f00c8028036007f0003078000c00000000000000ffffffffc7ff8ffffff8ff9f8c000fcf0003f3f0007f70001fffc3103061b80c718c9c87236773
  | 1, 11 => 0xfffffffffffff00c80280360070fe00f07fc03f03f00700fe00fff8ffe7fc3ff803e7e600f9f8cc31036818001818c9ca80000000c6cc9063f327e006107c07873fff03687c0018fff9ca80f8704fffffffffffff0018018006003c31036e1800d818c9ca8230704
  | 1, 12 => 0x3fffcf9fc7f38e7fe378df988cffffffffc3ff80000000000000fff0097ffc020fff8057ffe00800000000000001ce9ea83387840000000000000fff9cafffe777f39ff6f9c3fd8fceffaff39ff4f003307800cc01c01e80300780ffffff87c0038ffffff80f800c
  | 1, 13 => 0xf010f0f8383c7fc0818ff060733cefc91e47f20e316150cc1808c31036e1800d818c9caf230774fceff97e47fe0ff37fd7fc9ff8300fc01803f00e406300d01880fffffff8000c0ffffff8300000fffffffffffff0007e00001f80f000f078003c0fc00187f00070
  | 1, 14 => 0xfff8003fff0007f80001ff0ffffff9fc7f38ffffff8df9f8ccf7cffe7bf3ffe316157cc787bf00ff07803fc0fc01c87f00770fffffffffffff03100500c600b3cefc97e7ffe7e736357fcf8fbf00ff97803fe0fc07fd7f01ff8ffffff87c3c38ffffff8000000
  | 1, 15 => 0xf39036f9c00d81ce9ca8338704000ffe0003ff80007fe0001ffc0c6cc90003000e316150001800fff00e7ffc038fff8067ffe00cfff006fffc01ffff802fffe0070000000000000fccffaff37ff7ffffff8643c20ffffff80c98880ff00687fc01f03f80280fe007
  | 2, 0 => 0xc6009063c02703100500c600b0c6cc90603020e316150000000f00ff07803fc01801c87200770fffffffffffff000007800000ff00cc07803300fc06107f01870fff030fffc0c0fff808fffe000f00cf078033c0fc07d87f01f70f00ff07803fc0e007f07c01ff0
  | 2, 1 => 0xc31036e1b80df18c9ca8030704cc6cf9663f3e7fb17dd7ec7f7bfffffff800cc0ffffff8300780f31336f980cd81cc9ea83307840ff00f87fc03f0000000000000c3003661b80df18c1ca72367770c6c08063f027e316047cc787b0ffccf87ff33fe3fe17fcff87f
  | 2, 2 => 0xfc0ff87e03fe0ff07fc7fc1ff8ffffff81c0c18ffffff8038784f00fc07803f00fc07f07f01ff0fff0007ffc000fff819fffe073fff0007ffc000fff807fffe00f000000003c3070000007c06073fff0097ffc027fff8057ffe00bffffff87c3c3818c9ca8030704
  | 2, 3 => 0xf060f1783c3c7fc10197f06073f39ffff9c3ff81cefff8339f8cc3100661b801f18c9c27236777cf7cff8783038fbdfdf80f1f0cf00ff0783bfc7fc07f87f07ff3f31036f9b80dffc00007f00000fffcc97fff327fffe157fff87bfff030fffc0c7fff808fffe073
  | 2, 4 => 0xffffffffc3cf8ffffff83f9f8cffffffe1800d8ffffff8230704f3900079c0000fce8007f38000fff006fffc018fff802fffe004000000000000000000000000000c6cc0063f307e316107cc7873fff33fffc4cf81ff9ef83f878c03900681c001800e8028038004
  | 2, 5 => 0xffe7fe7ff9ffc000fff8003fff0007e60001f8cf00ff07803fc0e006107c01870ffffff87fff3ffffffffcffffffffffffffffff0000007006073fff001fffc007fff801fffe003000fc90003f200007ff8001ffffce0007e44000ff30007fc8000
  | 2, 6 => 0xc3103681b801f18c9caf036777f00ff07803fc0fc07e07f01f80c31036e1b80df1801c87206773f00ff07803fc0fc07f80001f800c6cc9063f327e736357dcf8fbffffff8003f20ffffff80018883c6fc91e07f20e716350dc18880c6fc9063ff27e316357cc78fb
  | 2, 7 => 0xcf7cffe7bf3ff18c9caf236777c31036e1b80df1ce9eaf33e7f7007001803c0070018018006003fffffffffffff03300500c8008c0003060000c0000000000000000000079fcfdf0000007f3e7f7ffffff9804300ffffff8d00000f00ff07803fc0fc07ffff01fff
  | 2, 8 => 0xc39036e1f80df18e9caf23e777fffffffffffff03262400c98883fefcf1fc7f38e7f7f70df9f8c0c8f080643c2003262400c9888fffffffffffff0006350001888ffffff8000000ffffff80f9f8cf00ff07803fc0fc1ff9ff07ff3000ff90003fe70007fd0001ffb
  | 2, 9 => 0xf00f007803c00fc07e07f01f800000000000000fcf9fbff3e7f70cefc90647f20e336350cc98880000000000000fffff87fffff00000000000000fc1819ff060730cecc9067f327e336157ccf87bc31036800000018c9ca80007000ff00f87fc03f03f80000fe000
  | 2, 10 => 0x3fe0001fc4000e7f0000df8000ffffff8644020ffffff80c8008f00ff07803fc01807e87201ff0fc6ff97e3ffe7e316157cc787bf31ff68183c18fccffa8031f84f31036f9b80df1cc9caf3367770c0cc80603320e306147cc1878ffffff8000cd8ffffff8000784
  | 2, 11 => 0xf01ff0f803fc0fc0ff8ff01ff0f07030f83c0c7fc1808ff060730000000000000fbdfdffef7f7f0ce009064402003300500c8008fff03ffffc0ff1ff80f83fe00f0fffcf87fff3f03fe3780ff88fffffff8000000ffffff8338784fffffffffffff1c08088300000
  | 2, 12 => 0x3000601b801f00000070060730fef0f07c7c3803f7e700f9f8cffffffe7fbcfffffffff2fffff0000007ffc3ff0000007ffe07ffffffffffffff1ce9ea8338784f39336f9c0cd80000000000000cff03fe7fc0ff1bf9cff2fe77ffcfff9fe47fe0ff3e3d8fc9888
  | 2, 13 => 0x7ff8001fff0000000000000e316157cc787bffefff7fffffffff7ff7ffffff0c6c08063f020e316047cc78080003368000cd80001ea8000784fff0307ffc0c0fff9c87ffe7700ff00f87fc03f03e00600f800cc31036e1b80df00c1c27036777
  | 2, 14 => 0xffffffffffffffbdfdffef7f7fcf1c3ee7bb0ff1bcfcef2f7f7fc3003661800d818c1ca7230774ffff007fffc00ffffe07ffff80fff336fffccd8fff9eafffe784c31f36e1bbcdf18cfeaf237ff7ffff0e7fffc38ffffe67ffff8cfffff97ffffe7fffffd7fffffb
  | 2, 15 => 0xf180003c70000198000073c31036e1b80df1801c87200770000000000000003e7e600f9f8cc3103061b80c018c9c87236770fffff07ffffc0fffff87fffff0c01030e0380c7180808f206073fffff6fffffdffffffaffffff7ffffffffffffffff9cafffe777
  | 3, 0 => 0xcfffffe7ffffffbfffffefffff0060c1003c307e010117c06073fffcc97fff327fff8007ffe000fffffffffffff1befeef2fffffff8ffe7fc3ff8fc07f87f01ff0000000000000018c9caf2367770c6cc9063f327e310007cc6000ff7fffffbffffffdffffff7fff
  | 3, 1 => 0xfc6ff97e3ffe7fc07f87f01ff0fffffffffffffe3f7f77cfffff0c6cc0063f300e316107cc7870ffffffffffffffccffaff37ff7ffffc97ffff20fffe357fff888ffffcf7ffff3ffffff77fffffff070f1f83c3c7000000000000000000f800003f000007800000f
  | 3, 2 => 0xf31ff6f9bbfdffc07f87f01ff00fefcf07fff3fe316157cc787bfffffffffffffff17fd7fc7ffbfffc087fff020fffe047fff808fffff07ffffc0fff8007ffe000000fc90003f200006350001888ffff3effffcffffffeefffffffffffffffffffffffe157fff87b
  | 3, 3 => 0xfffcc07fff300fffe107fff870ffffffffffc38fffffffffff8cfffffffffffffffffe67ffff8cfffffffffffff1801c87200770fff0067ffc018fff9c27ffe704cf9f3ee7fbcff18c9caf236777fffffffffffffe006107c01870fffffe7fffff8fffffe7fffffc
  | 3, 4 => 0xfffffffffffff00c1c20030704cf8f3e67c3cf81be7ee72f9ffc00000000000000000007000070fffffffffffffffe7fe7ff9ffcc31036e1b80df00c1c20030704fffcffffff3ffffffdffffff7fcf9f3ee7fbcff03e7e600f9f8cc3100661b801818c9c27236704
  | 3, 5 => 0xffff0e7fffc38fff8007ffe0000c0c08063b02703060470c787b0c6cc9063f327e006107c01870ffffffffffffffffff87fffff0f30ff67983fd8fcc7fa7f31ff4ff9ffefffbfffffeffefffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 430 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 430 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 430 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 430 then wireAt i else 0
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
  | 5 => 3
  | 6 => 111
  | 7 => 763
  | 8 => 555
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7cd8ffd369fbd8de5f2eabfc
  | 6, 0 => 0x9ad4445c9a584fad98f68fb99785756a96c107cd93b756ef9368e9198b5df2928a5aa5ef88f4d96c80fc96397df202007b0faca6797cc93a6fc211406f6fa57e6ac06b6967da50b167bd7f8a658957cf645544cf636591d65e274f1b5dde92ab58a6d56a55041ba4524bda185146481d506ae9464ca5cd3049048f0146e88b58427d182a3fc4d69e3eae96be3dc530093cd8cd993846548436dbc404367d8b87341e6166317fb7ad2bb088082a0f5d1e28f126a72668888c24d1a8e82407eae623c9ded31f86ee8e1f2b4b1e1dc3595a1b2480ac198355c21931702d18d63e95189f11e417279f040fc615a70a71f0740799517a0698656105acf573027340c3
  | 6, 1 => 0xfb9d83cff88335eff79687fff76fda23f6548f5cf5ceaf39f4252779f0f8f879ebb4cdcdeaec39f0e7bab1f1e600c71dde5ef027da335120d80ee292d2f72c8dd15601a3d09537d6c93e791ac0702913bff72e03becefe29beb09457b7235b84b6692583b639656db4c0be46b4983a83b211724fb0704765b063653eaf72c896addf09e6add19dacadbd771fab65bbb0ab053593a8d531d7a1fafbcfa1bdea7ca0fd18d4a059d0e59e5a1db69e143a959d316fc39cbdc76d9b58066c
  | 7, 0 => 0x127e368512244500120d0f3e118dea8810ffd79210730415101329a20facef040f06dfd50ee8f3570e509aba0d8f9ccf0d69f8b30d44c76a0ccc13680ccb350e0c96660e0c51f0e90bd7c23c0b81e4470b490c4e0b39e2650b09c8170b0790860ad93abe0a76fb4e0a6cb8d80a4f8d5a09bd396809380fd40909cb3708ec05ad08c240fe08b20ca80863fbfc085814c60768a04d07441413062182cf05bbb0bd05b2248e0587632c054c60d905395fc5052a474c051b021e04e462dc0484cc9b045303320439e12f03db3afa037c4310037872b203145d9702941f4d01fd467d01db182601c0a2e701b72d09017659a2014b17eb00d383ff0066647a00343312
  | 7, 1 => 0x28a528c0289455042890f6602763609f274327e326c39a67265d7657264d6d512617deba260218c6258c09fc2524ca4124c32f9a24a1ae6b2460eddc2404810823bce3782355f3872347de012290d028223df51721dd14e221418a9c212e70ef207c9ad71fa05fb21ecc99401ec5cdd51e8327411e5ec5b61e2997161e0e51b91dd253aa1dbc7a0b1dadbd1f1caf01861ca287441c6a61181c5be30f1c1b4f211b02b2151aefe2661abab82519dea58d19b27fe019a37236197950371935201219011df9184ad0d418015bb617e67a601720c066166030cc164e6955163fb80d15ff762c15b1ecb21556814514af4fe2133efebf1339c75f12e60f3612a9999b
  | 7, 2 => 0x3803903137f4c631376e6399373a618036412658351270d7347febe23422ace633ed0d95335a973e331534613299c5483289be9d3287521c328181fc325f8e1f31c618b5318f817d315db29d30e893b330bc4a9730437d853000cc942fee56932fa86fe72fa440a72f89bf642f4089992f3605002ead5b272ea2529b2e678e912e4788492e2af0ab2d9f5eaf2d8fa4172d6203c12cc663a72ca5eae82c8ff57a2c50a0012c4acb402c237e702c045f422bb7946e2b6264c42ae907422ab564ee2aaf75172a9acf792a8b34702a885f302a51826c29c4d57129bb27ce29815c6529225fd829048b8928f9a48f28e7344628e452cd28c6bb8728b0578228ab0abf
  | 7, 3 => 0x508cb812506d53d8505711a4501e1f45501ce2a5501468924fdc3e454fb2caa84f7e963a4e3b135b4dfcd8464ddede2e4d77ae3e4d6bad4a4d25200d4cafc42b4c6ab4684c5e41fe4c56c0dd4c3db3444bd606374b8939094b7ce9774abd17144a6e84e54a6806814a4e736549e8480048e19c7d48c6db9748471d164816ac1646ccef2a46469396462b4d694589d37445341eb34519501c45153fe044a568ac442d29ab43b5ba1a43a24912438f427c42c9e3424293acd2428bfec1427382b7426b860241fcdb6b41cb04204167fe0c4154ef524128b85840f555e2400f03953e02b9c43dab0aa53d971bcb3b57dab439db945139cd456f39b6afca38724beb
  | 7, 4 => 0x6783a8a9676907366760805466b227d966411bde65e27dbf65a24d6f64e7d4c5647e4f746455217063e67dd563e0daa363d7187c63c728f9633afe7f6310ce0162f9466b62d7f60862198d1b61c56d4a61a56128617bcd02609f99ef5fc674655fbf91bb5e48471c5e274f1b5dcf6f935d81b6995d3e28165d18d9145c3876e55b59b2a25af9b9cd5acaf7bb5a90a5b85a85d80d5a04736659b2f5d35850940e583bc26957ddbc9a57bfedd657bb222d5783654a5622cd8e55cf86e7554f41b6551b02c154907275542b245f53fd4ea653eb82d153c2e27f52f953ea52f6943352c2d7205297844d5205269551be0d8f51b50148513c83e7511fc12450c39b6d
  | 7, 5 => 0x7f6643967f172dab7e4e82577e1b46aa7e0913087dc6b32f7d8cc7d67d62cb4d7d5af2647cfd474b7ce7a7787cd33f867c4ebe947bf4f5407ba6b1a07b917a6e7b7562417b72c8097b72af877b4e07a07a72ed447a71ba6c7a5cce3079e783ce7928cf1278d1c25a78273e6277d5e44377a84a147787a4287718213176ba1dcf75eb62dc75b65fd37473effc73f94fba73f4cb46736ae7907318b35072e38dfd7203e08171febc1b71cd02fa715feca86f5170686ec382776eb8d1a76e4da1236e1219f96e0ebe566d80bd476d7b59a56bbd773c6bb2e8026b9b82a86ab91b286a91573a6a66296f69fa57be69c2e9c069758cc7695fc0e767d461dd67c03b50
  | 7, 6 => 0x93eb18af93e05e6793b6f3a1938c4e499386c3859240c0419236fb1a920f50a591e1bce6911fb8d79113a2ba90d9201f900065948f37f5358eb5b5648e69880e8e5a6f258e4a8ecf8e40b9f28df3f5888deb1aab8d6a1a8a8d44168d8cf9f0be8ce629d58b58c5d48b16ba4e8952466988fcd900886e29d2886a0c37885e78c287ef607b87a201c6875bae1686c8e14d8698f62585893227853724fc8415ca21840328a083d55b4e8395fa12838348b9833f71c2833f5a1382d773c58246141b821748ea81f6410c81ce4be3819e46d881801702815d8ac9813648db81123de181076e8080f5d38980a4e9318094a7148056f254802d20f97fb9bcc77faa3df2
  | 7, 7 => 0xa92d13a9a8564541a852ecffa82d0691a80f07dda7ad08ffa720b78aa71570c1a6c33ed8a69839a9a637fb6ca628a402a610798ba5c41861a57445d7a4f70ebfa4b6ab50a43b8c30a3fb36eea3af0e4da34e79b3a3158066a15be5dfa11191f4a07086379ffa87579fc969229fb95a899f4b0f349e7462ac9e6b6f7f9e68d2269e452f7c9d65f69e9d3b690a9d1ccf2c9ca4ddc49c1303029ba0ce089b8fb2109b704e7b9b44a3d49af6d94b9af487689a70e3e49a6ea02f9a0e4acd99ffa31e98825a89983d9f8b9805368397cd54c697a590c997332a14970e1a44966ea3a3966a7ec4963de1bd9630b4ed961fefa2960465df95307a5e95260585949cb6d3
  | 7, 8 => 0xbe2a3a58bde6e6a5bda6d551bd64c9cbbc7604f4bc2d3522bbc864ccbb22517abade83e6bace1b3bba9da9d3ba729a9ab9eb58bbb777c4cfb75bd1c2b73af671b710088cb6620455b62f9bfdb6187a33b496adb4b46c7d36b413a0f0b39c7094b398956eb3615525b34f9867b2e65019b2dc8055b2c0a3a0b285fa20b2754e97b2506c9cb1994c30b14d78b0b0f0de3ab0747da8af16551daee6cad0aedddec2aeb6675aae929915ae5d8f18ae27ebaaadf3dd7dadc0bf04acc004f3aca7be90ac9d4b7eac9d48e6ac954e47ac5e7183ac52b293abe58abcab8c3860ab7b7880ab5898efab117aa0aaf141e4aac1d3c5aaaa1b96aa0b4670a9f7702ba9f4ce58
  | 7, 9 => 0xd3cafca6d39b3615d32cb03bd2a0df49d223de35d1e92d5cd1aa6d56d12a6335d0d7dc28d06ee304d02833bacfebcd45cf1008b0ce860bb7ce6b3115cd88a925cd7e1076cd3d5fe9cc74f598cc2df9becbf53717cb53c068ca5dc551ca351ed0c95e316cc8bc9a67c85382adc7bf2e41c7a6a719c671ebdfc66feddcc6633619c653f241c647d548c63a18c2c639282cc59b4121c53766f3c5321e52c526a1a9c4d6d259c4ce008fc4843f77c45af3f8c416f2b6c3d14423c3272f9cc2babcf3c2931cfdc18604b2c151d37ac07bc497c047c27ec038cd43bffec577bfafb9a4bf9f4a40bf96f89dbf737cc9bf6b8354bf5a0d45bf48003bbf2e94b3bebf1cbe
  | 7, 10 => 0xeb827bdeeb73ce30eb6e6a8eeafa1bbce9d2a346e9cd3fa4e99097c0e7ff7344e7f9e7d9e755a81ae5d3c32de5b34c39e5714e56e57027a2e514bc35e4d4099de412214fe3f1a890e3cd5a8ae2c20252e21c844be1246560e0466f40e01c9ac7e00c9e04df3cf670df0e1470debad3e1de6b731addcca304dcd3cf97dc9f5b07dc2a033fdbbbd8b2db78bcafdb47a8dbda73b708da208f12d9ec8cf9d989b2bfd90f00bcd8eccab6d8c02ba6d8bb9b82d896bd45d85bfd9ed7a19b35d79a6020d76808e1d74b9fccd739dc77d68abccfd66023efd643a4f7d637f7d4d5ae3316d58334a3d5669d3bd4cea4a0d4a27a0dd4a25d6ad40d082cd409b719d3ec0409
  | 7, 11 => 0xffd52eb8ff8c2b24fe3e28e3fc7fdc5bfc419340fc0e5793fbe447dafbdf11d5fbb3eaeffb7fd8bffb639b9dfb5af1a9fb3a3c78fb35be29faa06856fa6d2ca9fa65ee1af9deadd5f9a1fff3f957395bf94cd436f905cab7f8b15aeff7b6f46bf78bf1bff75b0d17f6819ca5f6650233f62d47bff5f75e47f5edb246f574474bf3709640f35e7998f35013a3f264f621f209b1aff1fdc921f1fb92f1f19d3487f19517eaf1584bc4f0e783b6f0b53a11f003e6a9ef52fd91ef03871eeec41471ee8ec002ee617741ee28c7bfee090659ede317b6edceb31bedb1d2a7eda871bfed448151ebcdba36eba35667
  | 8, 0 => 0x1bfa5e071b5837d81aea0a4d1a8a871e1a69146e19cec22119532120192ce11d19056fde16fa6d0e168f19c1166637bb15c9f8f41526407d13e03d4013741cbf1325512c12afea601203cd3d11f5cbe511a79e7d1134d98b11337061102591bf100673930fd78a7a0fccaf800f0eb80d0e9f1ec40dd52f760d9f356d0d82bce40c773f860bfe0a830bc0d1c00b0609310a944c7d0a7c280e0a1fa6d609d68ccf09bf261d09b19a35099d670509362f25090539cd0803676207db97c806d3b6a905dedabf046acab20449746d04243801037eba8d0355db7302c99fc802bc1436029f3d030289b36701dbcf08011ae94c00e490f20066647a004957c70028e6e6
  | 8, 1 => 0x3a93fdb63a5d6d8d3924c8dd38116a73378e462f37839df336b8da2f3674907336703f89365182c53517af45340a2dc33380ffa73320e7c332c3fab1326090e2321af59831e4c1ee30f503c130ef0df9303d10c42ee480802ecb0af82e8161812e591a172de250752d5bffcb2c54b4db2badc3472b6edaf12b61d0852ace008a2a2fc90329c14690299e18fb2946da27292cd5a028c93b4a281f543527b71d7426eb8fd926404a902603f20d25d8f385254a64ef24bbdf5924582c842406283b231e9d2122a83ace211fad0d20e76f1520d53b2f1f1de2f31e57e5a11dedaf2f1dc9027c1db948421d941fde1d6cc1251d6846c41c4e46341c4397801c0a3f58
  | 8, 2 => 0x58afec95586cdc5d57f54e345709eed656f6dacc54faa4b654686e2a53a138d5536d36bc52f4ce4052c743405288adbf524063bc51e8ca485169f3c24fd860234fb656414f2f27f34f0792e54ef8d9b44de322984d1f0d0a4c976bcf4c3c1ed24b8bd0864b7de2204a0329c5493fdda948b8799548812873485d335648262bfc479eb2bf475ca739466ebc01463b720945ec0c41455186bb454ab35b4518904744fac76444a1f9124464ac9d43007ac4428905764273a13c426ce2424210a9cf41bedf3841a4c5f7416b83fa41579f7d4127055140fbaa5140bb7374404bf1993ff68f7c3eaffdf93e8e344a3d5b38783d4235f33d421e443ba10b093ab90383
  | 8, 3 => 0x7432ac4a73f2d57473c806ee739aba4d733ab402723112c270c409cc70c1f146709f29e0709007b36ffb47d66fe72bac6fdeeb236f9045706ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6db13d6a6d7021b16be59fe46b6945db69c5140d69a020e96990f250697fbbe56905f1de68e0a2f368cac957687be4eb686b79bd67fd978d666135b4661c891c64fe0ced6400e06063e0daa362e4a8246298b1d1627e9f37623d59bb61ea5a3f619d587e61437d3a60de9ed760a19aec5faa0f485f4adbd55f0070025ee1b02f5ec4e5225ec335395e7a70745e46c38d5dfdfb1f5d220a4f5cdd937c5ccd19515b104e755b0571925aa50f2358d9d41758cd413d
  | 8, 4 => 0x8dcdc0d78d8d8c8c8d7050208ca08ee28c922fad8bf9ac1f8bd5dd3d8af104c38a80765f8a59084f8a31c075890870db8836d17687b3c509878f7c00873abcfc86c9be128679d8ee8677b9c985f6784b85ac8cf98552cf1785096e7584c9034d848e733984554d618335bccb825646de821748ea81cb3c718171cb7680f8674380761e008065fa4a805cdfa18034127a7fd0a08c7f85e4ba7f3ab4d37f07cb617cd1c3137cacc4a47bf5a68f7be224367ba151157b1e6e777b0f0db17b0689127a915ed17a73dcc579eed83c79eac4a4796de2c778c1e0ef78bbf1df770394487656ba3b764b4d3e7610422375835276757c98e97546e97a74a06e0474755ecb
  | 8, 5 => 0xac905a35ac4c2b00aaab0016a9950cc8a9167427a8f87ef0a87d0737a7b45779a7a3524ca7a34756a787170ba77df1eca7325707a6132c8fa5740083a4690e06a4219285a3cc046ea2856c09a22ad984a1f93924a1dd5d1fa111ae0aa0a4cdc6a0580e3aa01ea369a011c4b79fdffdca9f7083209e7fde839e172e6f9d88b8ae9d5b548d9cbba7049c702a6a9bbc13659b8730c79b2729919af4a6149a41571d9a24df759a1ae87b99e605dd99a889eb98a02c33988a940b981aecec979ded4f978a38e5973ed5bb971b78fa971576b395f6170295cf9faa946101d89415222e93b48d9492e93b1e92271bc3916cbbed91361af690bb5efa904481bd8fac2484
  | 8, 6 => 0xcb9ed109cb56f0a8cb56e80ccb4cccc0caea6e3dcacc134fcaada87dca75c846ca2f2fbbca247a61c88e04d1c8056c20c78ef939c74fc98cc749d4ecc647bb61c5d12534c54fb822c4c3a943c3c94e1ec3ae8d38c28895cfc2838668c25b793ec25ad60cc24a4dcbc2054b3fc1162fb5c036677ebffa6377bf932072bf4f250abf043721bd7b5e73bcb2b5c1bca76cc7bc61b383bc493651bb949814bb31b7f4baf6b536ba1e598ab9344ae2b917cd8fb8d96746b8c5c946b8a6039ab6c6f64cb5f3d32ab5665fceb54ee1f2b5416367b4fa3f4db4cd11d0b36f1e86b1b9b89cb1935d20b1835a13b0ba412eb07cfb78ae13f666adfd6214adb40031acdaefa1
  | 8, 7 => 0xeabf0ec8ea6b2033e9b0e5b2e9ac4e8ae98d012ee923b1c4e8509b6ce815afe5e7b46f4be7484ecae646e807e5a0ccc9e548998ee5439b84e4f1973be4ee52bee454469de2b31bb3e2ae8a03e1f3f149e0d02450e08bc2bae071b020e052c65fe04b7191dfdc66f4dfb9ecf3df995cf2df7e4a35df333469deea97d0ded08536de2301cddd4e61d9dd3decbedb9cc1d4dad0a465d9ce1a0cd92ff8bdd92f797bd90f00bcd8f8827bd8bf007fd8a178c2d85ec19bd7575791d744e4e4d7202886d6755d41d6416443d5785759d4950c5cd3360f72d2ef3c3dd12c9509d10a7f2fd0512d86cf7e006acf2bfc21ced33472cea70aebcddad769cd087d4bccaea0eb
  | 8, 8 => 0xffcce61bff4ee851ff1600c5fea82cddfe272363fe1aa226fdae81a5fd78f5a3fd2dc5bcfd1bfcc8fcfd74c7fc967103fc85f879fbd7cab9fbb7c077fb8c9ad2fae06f9dfa3b72c5f9cf5244f9117f60f7cf5919f7705476f7367035f6b1a46cf65a6128f589f083f5596c0df4ea3e47f43ab31cf3f7ad9df2d80fa1f2d2750bf2721ab8f19d3487f1585dc2f0cb414af0ca0198f09436ceefced22eef8f5aa1ed407379ece66dbcec02065c
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6c56e85b2c2f82f95b46c7d36aa83b7faaa179779a31aba407be7163e7b9511f563e0daa3475dbbe83dd5d1c136c21e23325f8e1f30be6335227957f719d9378512859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x404308000086080400001010c200
  | 6, 0 => 0x6a0048618080002530808ba6a2186020000040100000008608005058054c04000008020000008d42028c1a86a980c301a350c05a805218602d40290c30100000200800000043040000849a8405cc464143010000086080430d4100c0588c418a602000010c100e00aa2a180f0055150c040000080200000010c100001a804101214d4430c040000218200dc214843012032820980800d40288098a6a218602553510c301
  | 6, 1 => 0xa0b00a980f0055150c043a6a2186020003004202643086498090194104c04826a2186020063014202000346a10117015050c040000128206000010c1006a1828618090194104c0400002182000000040100860346a180c30d4054c04006a1aa404002554c2020010a6a10100004020808006a01c4040000000001000008608043006350c040003298404d40290c301000002008000000100400006a00c4040000094103
  | 6, 2 => 0x6a00c86180c3006350c040000128206004254c2026a00486180800d4424809a8012186020000040100000002008000000100400282c02a60200314d42022e02a0a180c60d4354c06306a1aa602000010c100860346a1808000635080a180d1a8602d40290c301001a8021010000a53080a18051a8603cc46414301001a8051010011935080b988c8286028436085301000004a08195180154c0588c418a6020035002202
  | 6, 3 => 0x10040218409a8602003510c2012032820980f0055150c0480ca082602006500c202000008608000000430400000d2984040000040100000004a0818000043040000461a84020000094103
  | 7, 0 => 0x608100000010408006281c4020000000000001a886100800c932080400090144020062101201000000000000000000000006a21840200000c0102000aa071008000000000400ca81c4020031406201001906a1008000035040800ca21a40200360952010010a011008005805480400002982040000000001001b04a90080000038408004a12a4020020480201000aa03100800000000040000014202001640e201
  | 7, 1 => 0xc00090144020000000000001020b10080000430400000000000000000401000000c6a100800000000100020a18402000000000100000000018000000000400001a8204000390520100000000020001602880400010804020000000003000146a100801010588040009014402000000000200082201008011905080400000000040000000001000000000000041100804006a2184020001905201
  | 7, 2 => 0x328609008001200880400c018a4020000002102000006a0810000000000c00c00aa402000480220100082201008005505880400c00aa402000388520100232201008000000000c0000128206000000a10200000050810018840480400010144020000000001000000000080002028804006a21840200000021020010a0310080000000010008c1824020000000004000000000080000000000006a01c4020000000000
  | 7, 3 => 0x14861008000000000800000000060061101201001a86a900801190388040000000000000000410200000030808019430480400000000080000000004000346a1008000000000000ca182402000000a101000148610080000000000000000000000059052010001c20100800d405480400ca18a40200000d4102000004a0818019431480400000000000000000003000000108080006100804006282c40200600c5201
  | 7, 4 => 0x18000000000c00ca81c40200000d410200000000000000e028804000001c2040000000000001b0429008000000000c000000000400650c920100000010810000000000000000000040000000003001b0429008018c0588040000000002000180a201001808610080000000000000000000600000d4102001b0091008018440480400c602c402000180a201001a86a9008000001840800602184020000000003
  | 7, 5 => 0x2c2010080000000000000021220400001091020000002081000c13508040000004204000381220100232201008000000000c000001c20400000d41020010a42100800000000040007024402000000000100000000000019521080400000000040021484201001a88610080006048804006018240200654842010000000001000850588040000028204006540e201000000308100000350408000900c402000380a201
  | 7, 6 => 0x60081000d4430804000000000400000000010001c011008000000000000c2182402003510c2010002c0510080058028804000018020400000000020018862900800d4430804000b0144020000000002000000b08100180314804000012820600000000010000403100800c4314804000000000000028d42020000000000800000000040001014402000090c2010031880900800000000000001218402000014c102
  | 7, 7 => 0x2104040000000000000180a20100218071008008102880400ca2024020000109102002320710080194404804000c81c402000190c201000000000180041350804000002820400000061020031880900801802148040000000002000190c201000000000100000000004000000000600600852010000000001800d443080400808144020005812201000004a081800d4430804000b0244020000000001
  | 7, 8 => 0x6a081000160088040000000002000009410300000200810005502880400000000060005414201000000608100000000010008c18a40200038062010000000000000d443080400408244020000000002000004608080000000008000102a402000380a201000006a08100058054804000c9a840200000000030000000000000000184040000000004004300e201000320310080184254804008c81c4020000000001
  | 7, 9 => 0x2c861008000001040800011824020001815201000006a08100016430804002c02a4020000002102000000000180000430400000000c204000000000100000000008000000000c000000000600000000030018a091008000a35080400ca10a40200000000000020a051008000035040800000000040060095201000aa091008010935080800001a820400000000000000000001800c502880400000282040000094103
  | 7, 10 => 0x40810000000000400428244020000000002003284290080081430804000001420400000000000000000001800d4430804000002820400038162010031060900800d403880400428144020000000004000000000080000000004000b00c40200048d420100000000018000000000800c418a402003510c2010001c0a9008000000000000c418a402000580a201000346a10080000000008000d1a840200028d4201
  | 7, 11 => 0xb00a90080000350408002a8a84020063115201001284a900800c103880400c21824020000000003000aa861008000000000000001a82040004840201000006a0810000000000400001a82040000000000000aa2a1008000030040800001a8204000000e102000046a1008000025040c000000000600018c120100328209008000235080400000000060000000003000004a0818019410480400050804020020480201
  | 7, 12 => 0x5081000d4430804000901440200464142010000000000000d82548040064990402000000000100000000000000000000c00649904020020480201001a8861008000003840800ca81c40200320d420100000030808000000000c00ca21a402003510c20100000050810000005040800ca81c4020000000002000b00a9008000000000400641a8402003150c2010002c0a9008019443480400010824020025095201
  | 7, 13 => 0x6a08100000430400000000000000058c12010000004081000061048040000000000002150c201000000000100000018404000002c204003500e2010000086080000d4038804006a218402000000000300000860800000000000c00000282040000000003000000000180000000008000000000400018d4201000822010080006350804006a2184020065041201000240510080000350408008c828402000014c102
  | 7, 14 => 0x1a886100800000000040000000000000000000300000000000000000000000c018a40200600552010000000000800000000040000000000006008520100000000008010c100804000101440200600c52010030880900800d44308040000000000004644020100232201008000000000800001a820400000000000000000000801884048040000000006000384120100232201008000000000400050044020062101201
  | 7, 15 => 0xa608100194324804008c10a402000000000100328609008000a0188040020880402003601220100000000008000a43080400001a820400001091020000000000800c0304804006c024402000290c201002320710080000000000000021820000650c520100328629008011903880400641a84020003802201000004a081800000000040001024402000010910200000400808000000000000001a82040060055201
  | 7, 16 => 0x24031008000035040400ca81c40200000000000001c05100800000000080000000000000010c100000006a08100012028804006c10a402000000000000180609008000000840800809a840200630162010000007081000000000040003014402003010c2010018060900800161048040007014402000000e102000004a08180184404804006a1aa402000004010000000000000000003040800ca1924020000040100
  | 7, 17 => 0x1080800000000040003004402000090c201001a82a90080000000008000000000200000000020002a0a100800000000000000218200000010c10000000000000000e00880400000000000000000003000000000000000424408000702440200611012010010a4210080000000004000000000000654842010002c031008000000000000001a820400000d410200000000008001802880400409a84020000000001
  | 7, 18 => 0xb014402000000210200000a6081000c4314804000000000200048152010018862900800000000000000000000000000e1020020a6a1008001a350808000700440200600c920100000000008000e008804000b01440200000061020000003081000d821480400001a820400314d42010000000000800000000040000000002000540a2010032880900800060088040000000004003510c201
  | 7, 19 => 0x2180710080000008404008c81c40200028c1201000000000000194404804000000000600214d42010000000001800000000000000014204000190c20100000000018000000000800c010a4020000000003000000000200016028804006a218402000290c2010002c091008000035040800c6202402000000000000000000018018c404804006a2184020000080102000006008100085210804006a1aa404000010c100
  | 7, 20 => 0x6a0810000053040800000000000000000000002326a10100000058408000002c2040035040201000000000100016008804000000c2040000000001000000000100012304804002c804402000000c10200000000000001600880400001a820400000d4101000000308080015050804008c81c402000380620100000000018000000000000011a8404000541420100000040810000e01880400000000000000000001
  | 7, 21 => 0x346a1008001601880400091a840200028412010002c0310080012350804000b2184020000000003000000000080006350808000002c20400028d420100000a60810000000000c00c41824020020402201000146a100800003504080000100204000550c201000006a0810000043040000c010a4020000000000003284290080000000008008080440200000000000032842900800000000000000000000000000e102
  | 7, 22 => 0x20a01100800000284040060a1840200000401020001c809008000000000c000000000600610c1201000000b08100000000004006280440200610c92010000001080801010188040000000004000000000100024209008000000000c000702c4020000000003000aa0110080000000008000021220400000000000031062900800d403880800000000020003816201003106290080188304804000000000400620c1201
  | 7, 23 => 0x8120080400641a84040000000000000046a1008005515080400c622a402000000000300000600810000000000c00c2182402003510c20100000010808000e20480400ca0824020015454201003188a9008000000000400c21824020000000003000006a08100000350408000000000600164d4201000008608000180154804004080c4020000000003
  | 8, 0 => 0xb08100000150404000001c2020000012101000000000100000000008000001c202000000000300000808808000000000400002182020000000001000000000080000038404000000000600000000020000000001800003504040000000006000000610100000200808000000000800001a820200000c4101000000108080000430404000000000400000c410100000000018000002840400001a82020000002101
  | 8, 1 => 0x10810000000000c000000000200000000000000084880800000000080000000004000010c101000000708080000000004000001c2020000000003000000000000000018404000002c202000001610200000860808000001840400000000060000000002000006288080000000000000000000200000d41010000062880800001044040000000006000000000200000208808000000000000000a82020000000003
  | 8, 2 => 0x80000048404000000000400000000020000040880800000000080000000004000000000200000010808000000000c000002c20200000d51010000001080800003504040000014202000000a101000000a8808000000000c000000000400000000010000000000000000000040000000000000000a101000000b08080000100404000000c2020000000000000006a0810000040440400001902020000109101
  | 8, 3 => 0x18000000000c0000182202000009410100000000010000030440400000042020000000003000004a0808000035040800000042020000000000000000b081000004144040000000006000000e10200000010810000000000800001822020000054101000000000180000008404000002c202000000610200000828808000005840400001a8204000001610100000000000000000000800000000000000081101
  | 8, 4 => 0x3080800004304040000180202000000000200000000010000000000c000001c202000000000200000000018000001840800000000000000000003000000000080000008404000000000400000c5101000000000100000350404000000c202000000000200000000010000000000c0000192202000000610200000000008000030040800000000000000000003000006a0808000003840400001a82020000000000
  | 8, 5 => 0x90808000000840400000000020000002101000000000180000018404000010a2020000000002000000000100000028404000010a202000000a102000006a080800000000080000000006000009510100000010810000000000c000000000400000d51010000000000000000384040000000004000008410100000050810000003840400000000000000006101000006a0808000003840800000000000000016102
  | 8, 6 => 0x180000300404000001c2040000000002000000a08080000000004000002c202000001210100000648808000001840800000000000000000001000000b0808000041440400001002020000002102000004a8808000020040400000000040000101101000000b08080000000008000002c2040000000000000000b08080000028404000001c2020000016101000008a88080000350408000001c2020000000003
  | 8, 7 => 0x84040000014204000001210100000000018000001840800000000040000109102000000308080000000008000000000200000141010000000000800000084040000000002000001610100000010808000002840400001a82020000000000000000708080000000008000001420200001091020000000001000000184040000000000000000000100000000000000000000800000000020000000003
  | 8, 8 => 0x3080800000000000000000002000010c101000002008080000154404000019020200000401010000000000000001544040000000002000001610200000000010000043440400000142020000002101000000000000000000008000000000400000c110100000050808000035040400000000020000081101000000000000000430404000001c204000000000000000050808000000000000000000000000000000
  | 8, 9 => 0x70808000001840400000000020000000001000002088080000000008000002c204000004110100000000010000003840400000000000000000002000006208080000000008000002a202000000a102000006a0808000001840400001a8202000000e101000000a88080000008404000000000600000c4101000000108080000038404000002c20200000d410100000030808000000000000000802020000000002
  | 8, 10 => 0x50810000010440400000000040000016101000000308080000000000000001c2020000101101000000508080000058404000000c202000000000300000808808000000000c000021220400000d4102000000000100000058404000021a2020000006101000000708080000000004000000000600000c510100000628808000000000c0000000000000000e101000008608080000320404000002c2020000054101
  | 8, 11 => 0x508080000414404000020a20200000000020000009080800000084040000000000000001210100000000008000000000800000000060000000002000000b0808000004840400002122040000000002000000000180000354404000000000400000d5101000000508080000000004000002a202000000a10100000050808000005840400001022020000012101000000a8808000000000000002122020000006101
  | 8, 12 => 0x18000043040400000000060000000001000000708100000000004000021220400000c1101000000508100000250404000000000200000021010000000001800000084040000000004000000000100000000018000035040400000000040000000002000006a0810000000000400000242020000000000000000000080000000004000002c202000008010200000000018000035040800000142020000081101
  | 8, 13 => 0x30808000000000800000282040000006101000000508100000000000000000000000000000000000042080800000000080000108202000001210100000050808000000000400000000040000000001000000000180000430404000022a2020000000003000008608080000000004000000420200000000020000000001800000284040000000000000000000000000000018000000000c000000000000000d4101
  | 8, 14 => 0x80000000004000012a20200000951010000005080800000000080000212204000000a10100000000010000045440400000000040000000002000000000180000454404000010a2020000000003000004288080000000008000000000600000000000000000001800000000000000000004000010c101000006a08080000038404000001c2020000000002000000000080000350404000000c2020000000003
  | 8, 15 => 0x6a08080000000000000000000400000d4102000000708080000424408000010a20200000801010000001080800000084080000014202000010c101000000000000000058404000002c202000001210100000600808000030040400001002020000014101000000b080800000484040000192202000001410100000010810000000000400000802040000000000000000000100000028404000002420200000c9101
  | 8, 16 => 0x6a0808000043040400000aa202000000000200000640808000000000c000000c2020000006102000008688080000000008000021a20200000000020000007081000000000080000024202000000000300000090808000025040400000042020000109101000000308100000008408000000420200000000010000000001000000000000000000004000000a10100000420808000001840400002182020000012101
  | 8, 17 => 0x35040800000000040000000003000006a08080000430404000001c202000000e102000002a8808000032040400000142020000055101
  | 9, 0 => 0x4000000000200000000020000000000800000000080000000002000000000100000000008000000000400000000040000000002000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000010000000000400000000040000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_79 roots_79 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_880 : ∀ i, 880 ≤ i → i < 893 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 880 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 893 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 571 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 571 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4607341312389650797003237451957763967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95921__k11_aux

theorem PEqualNP.Outside.V_meta_95921__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4607341312389650797003237451957763967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4607341312389650797003237451957763967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95921__k11_aux.upper, PEqualNP.Outside.V_meta_95921__k11_aux.lower⟩
