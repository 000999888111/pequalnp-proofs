import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102042__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffaa0000ff000000cc00000000000000ffaa0000ff000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0f0f0ff00c000cc00000000000000fff0f0f0ff00c000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffaf0f0ff00c000cc00000000000000fffaf0f0ff00c000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (42, 58), (43, 59), (49, 113), (50, 58), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (72, 88), (73, 89), (74, 90), (75, 91), (80, 88), (81, 89), (81, 113), (82, 90), (83, 91), (83, 115), (97, 113), (99, 115), (104, 120), (105, 121), (106, 122), (107, 123), (112, 113), (112, 120), (114, 115), (114, 122)]
def r1sG : List Nat := [24, 25, 26, 26, 27, 27, 42, 43, 49, 50, 51, 51, 56, 56, 57, 57, 72, 73, 74, 75, 80, 81, 81, 82, 83, 83, 97, 99, 104, 105, 106, 107, 112, 112, 114, 114]
def r2sG : List Nat := [88, 89, 58, 90, 59, 91, 58, 59, 113, 58, 59, 115, 58, 120, 59, 121, 88, 89, 90, 91, 88, 89, 113, 90, 91, 115, 113, 115, 120, 121, 122, 123, 113, 120, 115, 122]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [91376292280920, 56192457070650, 91478965246065]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc00ffc0f03f0ff3f0f00ff0ffccb8c0efc0af6acdb2fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe40ffd4fffffffffaf1bff6ffccb8c5efc5af6acdb2fffffa92b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (50, 58), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 78), (70, 102), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92), (76, 108), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (98, 102), (104, 108), (104, 120), (106, 110), (106, 122), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [14, 24, 26, 26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 70, 72, 74, 74, 76, 76, 76, 80, 82, 84, 84, 86, 86, 96, 98, 104, 104, 106, 106, 112, 112, 114, 114]
def r2sG : List Nat := [78, 88, 58, 90, 92, 62, 94, 100, 102, 58, 108, 62, 110, 58, 116, 62, 118, 58, 120, 62, 124, 100, 78, 102, 88, 78, 90, 78, 92, 108, 88, 90, 92, 116, 94, 118, 100, 102, 108, 120, 110, 122, 116, 120, 118, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [116677857141848, 59503926335546]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007ffe03c0fc01fe07e0f00fc7879fc00f38f9ddf1ccb21b06edb7fffffe00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe882fffe93e8fd51fea7eaf17fd7af9fd57f3af9ddf1ccb23b2eedb7ffffff555db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (50, 58), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 88), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (81, 89), (81, 113), (82, 90), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (97, 101), (97, 113), (98, 102), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [14, 15, 24, 25, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 46, 47, 47, 49, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 76, 77, 77, 77, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 97, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107, 112, 112, 112, 114, 114, 114]
def r2sG : List Nat := [78, 79, 88, 89, 58, 90, 59, 91, 92, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 109, 62, 110, 63, 111, 113, 58, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 101, 78, 102, 79, 103, 88, 89, 78, 90, 79, 91, 78, 92, 108, 79, 93, 109, 88, 89, 113, 90, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 101, 113, 102, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123, 113, 116, 120, 115, 118, 122]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [67273369737274, 95859899256420, 95791585770072, 118023325505614, 116677857141848, 62789423883322, 118022704748657, 84865286035534, 50707682384186, 59503943178554, 117884759729265, 95894258735217, 84796566561870, 83821375470424, 29043361539416, 94756092467556, 60607749707834, 94687775650136, 84924913564260, 51811488913466, 115694326664792, 29078393349178, 93721411664472, 85123873268814, 67307729475642, 117884491290737, 118107830898264, 118023322756174, 96032976367960, 125607245145176, 29047656178776, 67273369803066]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 103
  | 6 => 840
  | 7 => 2978
  | 8 => 1437
  | 9 => 64
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe94117ba104502c1
  | 5, 0 => 0xa09e4093a05e9001a004da699a83724c956bc1cf932fe9c891d8d80a8ffda3438e9b461b8e6a942d87136f26865856ba86223dd88245f2f182392b9a8208eb4e811491348090cac57d0df0207352715072f7911e70914b92703800ac6c283da06235c29561222aee5dc7b4e55d5d7dd55bc4cc025a68470a51940e044ae72dee49650032488436174778e56c46a334f34175b8353fee27dd3c0ef87c37b902843710c813360de630310327822b14e01f29d36482281258322735b0be26dd5fd41fa98d221f90687a1cd31dff1cc5b8921c5880251bef82031b42c99913c7cdfb127e647811d315b60b214e0409683eda08714cd504d01dea01a3349000feab44
  | 5, 1 => 0xfee92294fdfa1376fda51cbafaf6c0c3fac06146f8a2a5b4f6b0ed14f3f4522deffcdb14eff6d62cec573db1ea0fdad6e9a34124e129831bdffd5260df22bdfcd77df5f3d4d9035bd41bd72bd3cadbd2d34fc143d339f557c536ced8c27c36a9c0aa39c8c0001079bf19e7b3b934c643b81ed2f5b5778851b4cdaa77b12cc400b10ab812a831b655a45b7e85a3af10c7a3748dd9a343dbeba2badebb
  | 6, 0 => 0x14e5620514a461921486977c1441283013aaf9b81327a08a12cdf13b1250de42123827aa123225fb11cc76e711c9966f116966be111453b710f35785108c6d931063c294105373700f60dfd50f333ed10f0e44cf0e1b980e0de084310d08b69f0cfae7540cb0938b0b96d2350ae554e40a4db9bc0a17cc220a039c8e098e666d093da962091a17e808b288a008ad5f230863b3ff08390eba08081b6f07b98ee2066e8a5b05ef054f05ee834e05aed416059b8de90580933f04c1f8bd047c4d100453b61d04392b8d0425aabe03eb20ac03da5f810367c46302ec7b430272a3ac01c6b552017ba99d01311a3e0108cdc20108764400f6d60b00c36fed0023177d
  | 6, 1 => 0x26a9ae172668b6c4262b01d12567e90525557ca62554cb7b25338ea1252d833424d2b39224ad55f02495a00a2494cbe223aab2d32377ca55236e4f2721e6d25d21b7d72220ce139020adadef201354d6200ec5f81f8dc9211f8a7be61f5ca9ac1f34ac341f2b51c31eaf896e1e3de8941e26332d1dbec5021db437791d7f29fc1d7cc1671d7b666a1d07eda61cc5b8921c2a42981c0eba451ba0c4891b766f481ad894cf1ab8dd0a1a55bd6219aa20e1199e7783199617be1938e70e18c1fc2418859994187993bf1869082d181042bb17f6bf5a16d0bdf316ad209c16acae38165ee3c2162aac8b15b69ed51580f02e1559b7ad15584644151a3e0d14e66f9f
  | 6, 2 => 0x3802d41437fb2b2d37f4671c37ea9a4a37dbcef537aecd14378e047f376d12df3701c371369e9847369897ea3635a06f353b8c76347aa6c63479efe43463c3a4343471d2341c769433742113336ec9d732f361f032af76883273700f31f16e9331909a4730d6b87e302bd0f72f8f9a762f7f58c82eaca9402e69cbf72db2f07e2daa1bae2d931e462d5535812cd822a32ca570202c6866752c631af72c5aabf92c4b05752c0753bf2bf598e62b156fea2b06eefb2afe22fe2ad51f902acd79df2ab83c9229f385cb29d36482294602452944279829373c2c28f5b1f22825a8d5278c87782783204a275b98fd274de0562721cce7270efaa7270d9af626bfd080
  | 6, 3 => 0x4cd7764f4c4809e94c1de78a4c1573b74bebab5b4bdb9c3b4ba9bd7e4b902a554ac6a4414ab494c34a9e9a284a722e714a2b2ba14a219f00497ecdd6493464f1490f44fa490631db489ef6d8487d01134868da88486243de45c809c8459a6b1c454b52b3452e3c18448bde2c4472445a442f1a90438601274346ee8943461fd943434c5f432ec2d6431b329c426c660442302c8b40d08ff04071785b406b17814067cf22401d5ec23f3a5df93e16932d3db75edb3db4fde53d53df9c3d4b0fe63d4adaa13cc953333c6eb0ca3b5b2e983b4164d43b2eeaf63afaed733acf61a83aa9feda3a6e1f5a39a3bab13998b78939792a8f3909b27a38a9b73d38686158
  | 6, 4 => 0x5e0cd01e5db1d4f85d45d53c5d1040955cbda2ec5ca5c0405c93bafc5bc6fe395b2ceae95aaefee659f3575b59bcf00f597410e7596fd25a595e29c1594311d459327815591270ca58a636275883b1a358351cc957cd163a57c4659e57a1d9da579a9c4c575a5fa057484d4e56f6aaae569945c4565053d3560ce59355c6e3025568fcd2555348b455217fe754fff91354e15fd154aa33fb54a33442549fb7ee5439ef0d535a31a6534f9b18526f17c752109a1b5205cf2651e5210151386da95116e6d550de276f50c0888d50b6a5b0501c8c73501aac924f6e86004ed388a14e99625d4e98e6b64e4b293b4e303c224e1cbce84d9787324d5dfd374d32adf9
  | 6, 5 => 0x74ebca7574e069fd7495e9b2741a191f73ce317d73a38fd571fb1f46719bc2c2717fb2b071426b0b71390a9b70abf72c7009635a7002a95e6ffc3df36ff7fd0c6f6609b36f1c74b16e1313286da36dca6d3561af6c54ffb46c3dd2a66bc1476a6b68e9086b0f42f06ae7d06969c10fb5690d441f68b128396807925567f37e87676edef567626a3366855993667c40ca64e3042b64d1f8d86489d10e6450a70f644abfd063ca26cc637203d9632f3113632cd8a06329868b6323985162347a86620da50361d9fc2661cc86936190c419618e4d9d615b11f060cc931c60b69345603bd9ea5fcd97a15f63f3e25f59af635f34755f5f27e5d65ec0473e5e4e5a3f
  | 6, 6 => 0x8533118984ee62b483d10844836f92b4836b2d9e8344ba6b82aed7a982aa36e58273204b81a4c1be81002d488086f014808074a57fd71a307fc6f6717fc118277f54d1e87f153dd87edeec3a7e76c3537e6c09bc7e23e54c7e1fd1f37e0761b57de191a77dcb55707d8a6ff77d42ef567ca145447c8e9b1c7c72662e7bad63887b041bda7af5f9be7aee6e397acf62367ac345bf7a9c0cf67a8cda5b7a78f9577a463efe7a02d4aa79e09f2679cd74b179ab4096791cabe478de373e789afcba782564de77bc5f3f7773518e774b8170771e8187770f719076e0827276d806df766897477652d462764f726675e2df4975a812e7754a99bb7529690575212808
  | 6, 7 => 0x97ac487c97abf0fe977e85559777ef8496c47de596b856e99687651c9680c5c1965bd351965048c5964888f796460fbf95b06cf995a78abb9554937894e40f71944398f7943610e79431a4d694148a1393b448ee93500b11927f8574920fdab592025d4e91be787d91983f6d911a602690edbfd490ec19bd90952a70904d10a48ff3bf028fe716068fd5198d8f87f5038eddcbb48ed9405c8ec6815a8ec247828e80a9f98e427e658e310d2a8d7d12818cf978fa8cf6f2258cdb9e198c95a6fd8c6c3f108bdb09aa8b72df238a8d2dfa89e12ac589a26f16890e09fe8848f5f187b037a58781bb3b8668db94865e3c6786207e31858214c6853e01b485380cea
  | 6, 8 => 0xaf9dbdf7af831903af5e5f85af27f2bcaedbb980aeb0c5f5ae48bf2aae471b6eadf4fb33ade86372acb5683dabf47c4fabd00267abcc06f5ab47dc4cab43e1d0aa56efa1aa23b19ca979e408a8f82a4ba8e83bb5a886fa0ba8169d9fa7f347a6a7a89b94a7316ecda6f8aefea6f79ebea692d3eda4416bbaa3e46ebaa3c8c24ea3b2881aa2a8970da2901207a2565a3fa22fd0e2a217b092a1dd87d2a19f6d1ba1951a42a0a4f11ba038174b9fff68799fa72c189f73e47d9f550e1f9f40a7aa9f10b2649defca9d9d75d2bf9bdb5fb49bafd0c19b7d56949b689c559b2c474c9afd37159af9c5ef9a8517c79a17133599f12f3c996bdf4c9822c85897d678fa
  | 6, 9 => 0xc5a1fce2c58ea84fc57362dbc4cff4c7c405e489c3163670c261d42cc18e893ec12fe0b5c11ed75ac0f0c566c07919eec067cfb8c001035dbfd490a2bfa41dd4bf65ab32bf557c39bf2e0c2ebefcad10be4ff4a6bdf8c20abdd36f43bd58f4f8bc882c23bba5f8c1bb7232dfbb2b1154ba5b24fcb978ca80b9653da6b96108cfb9587aceb8a28333b880fc5fb86250f7b820bb3ab7f56bfcb7f06496b7c8712ab7a3f10ab6b6cf90b63faacdb586d272b56bc6fab50165c3b471ee31b4637d48b4623fbcb4418bd9b422a4b6b40c59beb3c7c284b363752ab32de9fdb28d764db25d8348b1c02771b1bec924b169cf96b14341cfb0c8b524b0b3b145b02528b5
  | 6, 10 => 0xd6ac7da3d6630c9bd649bcb4d60cc101d5c60785d592d06dd4faac52d4bc1bbbd4bb9b4cd4a4528ad42102fbd3ab7f1bd3815378d36a3eb5d31d94fbd2acb701d279167bd22f1d96d222df38d1cab274d16e1c26d12d4ba0d0c9846ad0a8fb14d0935cf8d0382f70d023ee11d0236fbbd00ca3a5cfdc667fcfd33c38cf8ef8eccf3482bdcf2e1a74cec49cddcebbd889ce90be1fcdea721acde65654cdcf772dcd03c51acc06dc47cbdd043fcbd5d9e7cb94e89dcb868211cb2effdacb2905fecb191457cab14746caad4e53ca291862ca11cdcec9ff8173c9fd4416c9439cb4c78060efc753d97cc72eb090c6f4f36dc6e596bac6400624c6205212c5c57b21
  | 6, 11 => 0xe992a6afe97fc11fe935bca7e8a949e0e885e82de884c6d9e8566b1ee824142ae7ac0757e7640347e759b557e74f12ace704dad0e68993a9e5fdca8ae55ecaf9e546c071e4f6f84fe4a6b8cce4527f04e3fe1362e3d628b3e3a1240ee3157cc8e2683a77e2458214e20e3f73e1f7c69fe1c1bdcae12eaeebe1039e56e0e02405e0a272b6e05d2cebdfeb046bdfd7dfabdfc51c8ddfbabc05df942787df58a7b5df485ac9df4548b4ded1a7a1de4330b1de3a88addd74217bdd4dcfbbdd192165dceb6e49db15bf14da958fe1da94d0ddda773a10da51a297d9bb3b2ed8f00c78d887cbf1d86c04d3d841299cd81fba66d77df5f3d755e02bd752f8fdd74f0810
  | 6, 12 => 0xfd1fbb84fcf09ceffc6d886bfbde38dbfb787c66fb47a9f5faff9717fa9a7e07fa843f5ffa3b7fd5fa01573ef9c7130bf94367fcf9288e07f8f44c53f8ee0525f8b11fbdf824cbf4f82306a0f7b2a822f709fcfcf6d10e5df6cb8f9af6a95ceaf69853edf645d9def609d519f5d78a13f5bb1b0ff52a54d0f49403c3f490ecd5f4549e28f4497d07f42351d3f3626676f337ba87f3284a41f31c786ff313d06bf2bfdd2cf2b812c7f2988e5ef20691f6f0c2462bf0bfcd4af0a7a8dbf036dc43f02e48acedd51c91ecdf1bd7ec858f4bec573db1ebc4faa1eba373cdeb5d4d2beb4a2790eb4a249beb4332a8eb05ebb3ea83df59ea2509f4ea091f01e9dcf9eb
  | 6, 13 => 0xffe0e2bdffa2e79bff64e739fedec678fed3f6a6fe58dc70fe4b8347fd925305
  | 7, 0 => 0x531292b052e909a052a474c05154b010508f76c04d30b6e04d04f7504c9cdcd04c8ed3704c274a204b784ae04b758f4049def2604952179048b09aa047e33be0451b7250406ef9303e4f64203d8d98203d63cb303ab2eb5039d8bc8037b8987036ac18803652a720357ab1f034829b8031d5df9030285c302f837d302d6b59702cd2a1102c3ed5002af43b602a8b174029cf2ff029260bc02862a770285c8da025be685021931bd01d9bbc601cb171101c7c30c01c0a2e7016d22d9014b17eb0145ee080108cdc200fd4d7500e3454100dce48f00d8554d00d3eb2400bde8f600bd337000a618750099c77000957acb0074a1c2006f46740026efe000086ca6
  | 7, 1 => 0xa503fce0a4627ff0a35e04f0a106d070a0cd57a09e8b8d709e815d9098bc15f09380fd4092ba0000929abb70918becb09148d1e08ff991c08ff05a5089a90f10891d3ec08756717085d631f085741900854b334082931c7081f8119080ed28007f001d107ce088007b3f6a5079c6dbe079798d6076ca8b5073ebfe6072f7f9a0728576d0703f3cf06f3af7a06eb86ba06e6a5af06e1b52406de819706da9beb06a7373d06a5887306931115068b2225068504fc067fba65067e8d70067b72fa06702c4b065e6867064ace1a0648ba3e06477c68062a64c9062261d5061c45b5060df97305f4311f05b0d54a05adbcb6059b8de90593684105356f3f0534e27e
  | 7, 2 => 0x120d0f3e11ed677b11ec4a09119b4df51198e55d119491301184775f115dfbf9115b715011523d8b1145213711191dab1100ace410fa400110e7060f10d8fc0c10c2f50510b8574d109402711090d49310856c4710820ec210666bbe0fd7ca140fa5401f0f6354fd0f5d2be60f544ec70f4c529b0f00e8f20ef32bf10eea8c280eda3acc0e9bbe830e5087eb0e18e35e0e150fb00db24e990d1c85c60c7697f70c60c8a70c52c6710c3ba01b0c3670f10c33e2950c319ad70c0893570be626c50ba052fb0b9faaee0b5dff560b4e86960b4694160b37ca880b1def470b0bcbd80b0786ce0ac65b250a91bd830a91929f0a8682730a7fa2dc0a6e173a0a577950
  | 7, 3 => 0x17115e691706d02816f60d7916d9da4616d5794f16d5435716c0768316aed34e16a7009316a045db16943bb216940d8a16658c1a166030cc165ad6cc163d2d17163044fe161db57d160187df15fa42c915e7beba15e1007b15c96317158ea45c157da31b15670eae152fb4ee152e337515245098151a3e0d14e9bf2214e1ea7814c20e4a14a27132148bcc92146ac20b143cdd4213fdc17713f7d32513f61b8c13f1825713db80c413cca60e13b7452f13b644a213a9910b13870ab2137d159a13525e14134bd7691336bf781310a96d130fd46b1306919e12d65d8612d1ff7e12a87f781295148f124f981e12468c381243219912373fbc1217d21812101224
  | 7, 4 => 0x1c71e4881c4774511c1fbec51c1b4f211c0f84c21c03fc361bf5e1041be51b771bdf78cb1bd8fca61bd7173a1bcad3701bbca6341bb5f8361b93884a1b77b3c31b4580a61aefe2661ae869901ad7126d1ad6e1dd1ad32a771acd78dd1abab8251a8af6b41a7d1fc81a7a907b1a4f9eb11a4307a91a42a17d1a39ebfb1a1bdaef19f6988819edad7f19a027c1199cc2f119352012191fe1571910df2a190ee44f190d62d6190c087619011df918c30b6f18be3e00188ddd571874ded018639dcd1827dd85182592c0181c0ca31815c0da17f82e6017f3691517dcf0d817d0b1b817c643f817bf34b4179f56e0175f864b175e0d31175808f01720c066171304c6
  | 7, 5 => 0x2271615e224177ba222e29c8222d056d21fd997521fc0c0b21f97daf21aef5ac2192358f218d87cb2170420621377e6e211c5a1e210f932220fa014820f2b3e120e38a6120d7c66920d44a1520cd6dc520cd21e820beddf120ae554020a3fdbf20917237208e2214208cfc252086e9f0207ba2a32014f6c6200418631ffdbfd21ff036351fd811c61f111cbb1f0a80901efd96b61ec9a6f71e89ccb61e4c00cf1e4bb9171e22fe391e1458bc1e12f9cd1e106b711df8bd821de6f7991dcbd4a91d821bb21d2110ea1d1043301cfa78231cf51ab41ceb37d71ce40faa1cdfae901cbc460c1caf01861cadccc41ca7503e1c9b82401c9097a41c8e841f1c8d0fad
  | 7, 6 => 0x277ca5ed2757fe68274327e327240e7a26e631ac26bde4b626aad17526a0a84a268b5817267a268c267858ab26668a4326653d7e265d7657263606932616ccf42604191425fe02b425fbf88525d0e70c25c8bcd825ba81a225b64e9e259602d1257f37082557fce4254d36b0253a3e042523cb9b251ff9a0250f809b24dc2bde24dbb8c024d2d63e24b64aa324b2ba81249ed592248f15d7247d0fd3246cacb824510b1c2438194724115f1d24032b8823daaaca23d7913623d66c0123c3d3e623af8cc423a126b023977c0c238c1e28237cdf752378220f234391fb231151c223100850230438a22303c0fb22fa8dcb22ee679722e906b42277646122732d06
  | 7, 7 => 0x2ba14e5f2b895bc02b775dd72b6ded562b6264c42b57f9062b067f2b2aff62512aeb6d2b2ae9ebb22ae907422adb17f52ad51f902aafe87f2a9d14172a974a332a838c252a5c92ff2a529f2e2a23f4e029ffda8d29f8957f29f385cb29e3487529d8b8d129b979b429ad3a942992d30e295b615629529a61294e8bb3293cc1c1293a71f92931c02929118cb729059b4d290193c528f77bf628e7344628ccdb7c28be297128b9adba28b5ac2028a985ec289e16f42899f5ac289969d0289455042891e9e228727a44284d8d95283e12892831dca628115a8228025eef27fd4f1127f0a73527e6ad5c27e4ecb627b71d7427b0a806279ef905278b7ca527805611
  | 7, 8 => 0x30be633530b8c0893084f21b307f41a03065364c3043c96530166e863015306f300cc547300855542ff316df2fce003c2fca71a22f9746aa2f81dc8a2f7bea182f622c852f4f3ae72f497c342f3605002f3496002f2ce4cc2f01caf22efc0c8a2ee83a8a2ed47f692ec3067e2ea7b6542ea2529b2e6d20802e62bb862e5b0b2a2e5488252e376a9e2e2d98992df7d7e62de1a7bd2dcef4e22dce62892dc3e1b02dc2dfc42db7a5782da28bf22d964cd22d920e5c2d8fa4172d5390b72d4018832d3c4e342d0125432ce98a792cc663a72cb872442c9b14692c9af34c2c8ed7c32c7c665d2c76e7bc2c6000622c4f87552c4b05752c46766c2bb31bf82bb265cd
  | 7, 9 => 0x36a54b32369a158a3684790b367e3a47365aa9d43652973f364a85543642a918362166ce361e67023615600935d2ac59354007b0353cf9ff352d674d352a87163511e8b53506e00b34fe19b334ee810e34d99d8934b1ebf2347febe2347ab70e3449c6413422af8e34194d79341521d833fc8fad33f944ca33f4f10c33b070ed33aec53733a2557d339b81943386d2de336bcf1033472065331534613313e5fc32b0d2f1329b66cd328181fc327dfa05327c845f3269850132607e9c325632be323d584732385ea93233e70f322ea59132226dfb31fa58a831d1f65631a30c97317615bf315e8093313f2de730fdb59830f8a76830e893b330cc821c30c18748
  | 7, 10 => 0x3c26095c3c1464d73be0fc763bdd40a63bc6ce883bbfd1513b8dcaae3b801cbc3b772aa23b56b80b3b41eb9b3af7f12a3ad32eb03ac8ab9f3a7944eb3a73dc373a6e72be3a6dfa2b3a6769953a5a8dcf3a46a4433a3f04ee3a15bdcf3a12801f3a04e49639fd135939e3264c39c4b5a939ab11f439886664397755e63976a0a93971f2543969f3d6395d73d2395d477e395cdeed39529d453927368d390e57c4390ddb2c390a1faa39023eba3900f2a838b37c9b386169bc3852cac13822962437ed4d1737eaff5a37dbbf0e37970a7e3783701d3768ce1f373c43c53714f1c436ee023836eae53a36e290ee36d70d0736c96b7d36c2c61036b1bf2b36ae2358
  | 7, 11 => 0x427afdc542745525425cbab8422c28b8421ddd71421a610e4207394041f734be41e127b141dca50e4173eeaf416478b3412de94d4128b85840d2088b409b8bc2406ff8b6406732c94062af31405c40e3404f3bbe40438986403f4462403878c8402e194f401d5ec2401969123ff50f153fd7371e3fc7ecea3fbaa9753fa462ac3f61959f3f565a033f4384b93f3f760b3f3928bc3f1870c53f0028873ec2225c3ea6761b3e9e3d9f3e9706b43e70278a3e5784fc3e453cd83e43a00d3e18055d3e02b9c43df1af803dab0aa53da1925e3d8a41553d6d90453d45f12b3d459d153d0b30453cabcc2d3c799cf33c763adf3c75e47c3c58ab683c338dad3c2b97fe
  | 7, 12 => 0x48a6f85548a074f0485aadf0484b38dc48471d164842a79c483e998a483adfd148171bd14803ee5847f4ffc147c2e0ae47690df24767001747555d4e474f6aeb4740aba6472c79c247227eea470492d146ec3db946e2998046c0e4b84699e124468e74ce46510cc946343317462bf693461875a5460ffb6f45eb763a45be6a7d45baed5245b5c21a4598f8e7459003fa4575c7ca45553f884552fee7453e4e0444f1bd3d44efc61444e89d0944c5664a44aa00eb448bde2c4482dbe7446036eb445e0ad8444e344d4434ab20442e6dcc442856a043ff3cc743c02be143bd80ee43a9c22543a7e3b5434e2aa442fea59e42eea78f428bfec1428aa71b427d6d00
  | 7, 13 => 0x4da15a284d9dd3c94d8ff10f4d745a754d5727714d568f574d1e74774d005ddb4cfd8d2e4cdeec904cc975b84cbfb1264cbf4ce24cafc42b4c9e3ebe4c940c4e4c87408b4c83a5fa4c55cdc74c30b8a94c1f5fb94c04f3214bea8d404be803844be2eb4c4bd606374bc22b444bb611254bb054c54b8645984b526d134b4b224f4b49022a4b467cb24b1ddb444b1d24574b16c5504b0b215c4b01ae4b4af7ca634ae07b7b4ad4bf8d4ab3b23d4aa191504a80849f4a77870c4a7565e54a4c441249e1d71549dd75b749a2a26949a100fa498c6bec4982a83a496638ed495d7fa1494aa0a149489e2a493c11254925344148eba98648ea558748d1af4748be5a61
  | 7, 14 => 0x5443b3ae5442c475541c01f0541639a45410e65d540b8bee53fe502253d69f4a53b74a9a53a4f465539ee27653877f185340ee3e532037405302960f52f635d452f5349d52e892b352bede43529eb812529265b7526be1095205269551bceae651b27c0b5192d435517d032a517586c75132e2df512a4ed8510e3f3a510ba27b510786b550dcb16350da0ef250d842ac508cb81250767cff504b4d28503ee0055025c54b4ff76a124fd24aa64fce385c4f8217a04f794c924f5f5cd54f3dc68f4f2f8ef04f2366ae4f0792e54ef26a844edfaee24ebfaadc4e98e6b64e91e46c4e6ece624e55f4f74e3631694e13807c4e04f6154deb8f024dd2f6ac4da4a55e
  | 7, 15 => 0x5a659f515a3f1ea55a25d2055a1f30785a1bef285a0cd1305a0473665a022caa59fde2ca59b96e7759936b9e5991bd9f5991b0c859775ad45973576b594d3193593190ac58b753e758b6388d58603fab585f81d55843081a5833e8685821f3d65810bbf357fe302e57e3f66c57bccfd857b392b157896fd0577cac465756bf3657105f8757070c4f56cf2e8f56b5173b56b3e7e056b3893556996fef566de42456515fdf5644c5d0563cbfc7562077c355e5f96d55de241e5596417f55919f6c55801ac5556ef3b3555e2174555b6abc55440f99551bf51d5517ad0b5506e36754ff352254f0ea9854d16d1a54c5c3a154b6764c549851f05476faa35462dc16
  | 7, 16 => 0x5fe8db155fe1b2e85fd6473d5fbf91bb5f80e1005f722f0b5f668ab65f57bf115f4ccf1d5f4173ee5ef28c9d5ecd45525ec6fa7f5e7eeda35e7a70745e656e0b5e5e39bd5e3f459e5e2af37d5e21f32a5e168d085e087dba5e0842b65e0501665dfe5fd95dfd2e695ddd22a35ddd122b5dd98a345d448e255d378f395d2a089a5d2251fb5d2039a05cdf973d5cde37275cdc6b8f5cc5affb5ca815a85c9683485c911fb65c8581a55c6f7e7f5c6f06355c5f392f5c4423e25c240b335c09abb45bf9ce315bf3cfaa5be0a0df5bc1c96e5bbbe13e5ba8fc525b5bdba75b56835f5b50d13e5b2f385c5b2601d15ae63bb05ad2b60c5ac05dc05aa9b1995a9addfb
  | 7, 17 => 0x6604f7c46602c52a66028f3c65f834e665a3f96a659cd13d65961224657fefb36565243c654ca819652e41b764e9940364e7d4c564e4a61b64df1eeb64cfb05664c8f191649007776489d10e648545f664271bc16401096263e67dd563d7187c639973c263598c0663549fbc632f3cb5632d3374630aa442630a18df62fa3f2962f2ad8e62ece91062d1bbfe62c5b00062c3733962a326b5627a80196279d8166252273e6236c44d62270064621c3cdc620cfb8261eaee6b61e7721761c4ca096176ff93611354e861109d0b610e0eaf610723526105ed1760fb732f60ed95f060cc931c60c7496560ad96c6609c33b860927ba8607552796026668c5ff81b61
  | 7, 18 => 0x6b7def1f6b71051d6b4f0bcc6b34f9f16b12ba756b0f69a26af397156ac05b686a8d8bfc6a7ae5b86a5d6d8d6a5b11cf6a3769326a31dc946a22f4e86a09992e69fc764669fb154c69d8222869d17f0b69cebe9e69c10fb569b6262069944ca76989a0f6698375266938c5786937a9b76931d89668f996fa68f4ce7068e6710468cf74db68ca457668c9207468c8312968b221076884795d687ffb5a6875f8cb681828b06810f87c680d38bc6808ce9367fdda8867f8662167dfa94067be211367ba188f6791cdda67886c83678286006770f19467626fc1675ce0b8675cdf6967429e4466fc8cd366e9484066cbbb6066c92d0466adc6b4669d7bca6620dbfc
  | 7, 19 => 0x7199e6aa718f5416716ac3be71483d0f713c407e71390a9b710d8c1d70abd6ca709007b3708f8134708c04e0706079157041b6be703e3a6a703d20ac6fe18a426fbcbc376fbc41e66fb99b076fb0790f6f8c24ff6f8996a36f61bd9c6f0d31046ed9ebf36ed607c66ea2cc196e93a4626e8dae2d6e73a3556e730c246e6c0d696e6463096e5d3adc6e295eb96e144d456e1219f96def1a866dee6d9f6de910696de78ef06db19ede6da50fba6d3864836cfe579d6cf638bd6cf2dada6cf2899a6cc2c48c6cb71cf26caaddd26ca2f2a26c90cb956c8448876c7766d76c5f0b096c55282c6c3955c36c0ef7276bb3172d6b9f19b56b91a0936b828e3b6b7f01cc
  | 7, 20 => 0x769aab27768628ac7679e2cb76689747765476527609b9cf75e8ae4a75e5f45875d861e675b65fd375ae762f75990a0b7567283f7553ffb375517b82754a76b3754723c5753cd87c7533679174ffc07c74fcac3d74d6c80574ae44da74849a72746f70fc746eb095746a552e744b2fc673c3faf373b41ee373a42ebe73a2ad45738c67d0737b8eb1736600f473631c917347d38f73405c567321822a7320474f731e70dd7318b35072ebefca72e6cfca72d46a6072cd55e772bce2ca72b66a1272b15712729ab36a729972dc72723b477265fc27725c1e6272395a88722a8a6e721a85c3720bcf6a71f9328571d1ec5d71d18b3771b9222871ab680f71a13f9a
  | 7, 21 => 0x7b7562417b71c0b17b6994847b66a0957b6057077b5428607b4e07a07b35e3317b32a4e67b30f11c7b2929c17b2665c67b2246947b205a2c7a9af9cf7a94adbc7a8977857a7d51517a7d1bd87a7bde1f7a7180d97a618aea7a3c7af97a33cbf27a219d0b79f6d08479f31e1879a807f879945916798b3f53797f781b796f7775796f10ab796ca7a07964f55f792b006d7929a61478cfeaa478c5d11c78bfda4378af36c178a679a978975718787d85aa787a04a678756459786ac26e785591a87843119677f5cd547791900277808246776d562d775bb929775abe127756b3d0775303c277210dc97713c9a17708e95a76f458da76f2570576cb073e76a42ad4
  | 7, 22 => 0x829a64a382688dbc8266625e82649a2082268c01821ac3468215a08081b2137381a401858159c9f08156f9b58141899c813e4678813bbc6e8135f7ea8130b352812d36fe80d89b0680b0623380980f6f8096d1e3808074a580761e00806297bd804fcc118040ebe58031dae58028538a7f7740317f16c98d7f15e1c67f0d5c5f7f0181c57ee2ae6c7ebd748f7e93545f7e1cc0b37e1af66f7e0913087dfe23147ddf644f7d7f39fa7d6c15fc7d58310d7d4e079d7d475ee27d4424c07d2cd0197d2177ed7cfd474b7cf9946c7cf068a87caee35a7ca145447c8e66227c6b15987c64985d7c6316e47c5a822b7c0960437bf5e21c7bd4fcb57bc7bc8f7b92d590
  | 7, 23 => 0x86a6bff68698f625868e9052868ac88b868151188676cf718647bd1d8645f2558639e871861d5844860495ee85fcbcd385ef501e85eba8d185b6d667859142d485894642857d0f57857a9b80856331c085325e86852758b684d1ef8584bb0bb784b0128484a63bd984a2a9738496e31e8494ef12848f9194847892e484648dad84554d6184518e92844e253484408b86842f58ea842ce8478429fe23841b5931841491ff8411c8bc83e2b03383d8973a83d5cc5e83c5bdc983bdb7d783b60a8a83b5fb2483b3d10983af9dc383af0ef98395fa12836a57f883420aeb833ce7a08327345183134f62830e79c082efcd1082c7909582af60f182a48f0e829bc4ac
  | 7, 24 => 0x8d126c0d8cd964bb8cc75b0d8c5bedf68c3f7de58c384a368c3351a28c1c911a8c00df6b8befe1b18bee0bd78be79df08bd8affb8bd3b9018bcf54e98bbf66068b313f378b00c48f8ad60a1f8ac96ee18aabbf458a960dca8a55d2268a344baf8a0e8f9289fc154189d827e989b4ce24898c180c896d434e8959ec9e895177728949df09893746ee892a42ff88f805f588f0527d88e82bac88de689b88dc4f8288d3e42b88bc8d9a88bb8eed88a91eb688856b3a887def868876fd148850a225881bae0988100a5d880cee8687f7e5ee87ef607b87e642ab87e6404787df43fd87bd0df287b4eac2876543ae875bae16871c2c078706894b86db185886c4cffe
  | 7, 25 => 0x9162ab099151945191469563913f8f6791238f3e9117501e9113a2ba9110daea91109a7f90fb7e4b90faa97290f0952e90bed4759066cae3901c17b5901abae7900d9bf08ff1716e8fd9e90b8f9cdb348f978ba18f5a87fa8f5371058f4c2bd98f4736618f235d358f212ce38f203fe48f0e14ce8eef412e8ee289038ed7b53c8ebddac68eb24bdd8e8f31768e7735888e6aeefe8e51afca8e441ff08e1d882c8e1bccad8e112fb38e0bc07a8df2c8258dea01ac8de891008de4625f8dc931fe8dc0fb368dbf47778db185918da56d178da15e9c8d93fd858d5a122c8d4c72af8d44168d8d391bff8d38fc838d32f1478d31ab898d2a907c8d20592c8d1a424e
  | 7, 26 => 0x97ac487c979656a2977eb8ed976dcbb09752cf479749932f9741ea319734cca297332a14970afad296ffd3bf96ec295d96cc2a1996908a20967128a0966c1a70966ae86f9661c83b965daa8996460fbf9631d63d96112d2195d7360a95a90c1395738f3a9564ff6795100f30950e8f5a950e478c94eefe0194e3145094cd206b94cb537794b35c5a9430861d93ff3e4593da54a193b4f316937bc7e49347b7de933d92a9933652cc9334d6a19330a26b9311d40a9309bfda9303171f92f47ab592cbdb9a92c9a7e992ad7b999274984b9271097d92581d029254013c920711b691d10b0191bbdcff91b86f9491aa172b919a97cf91945fd99181ceca9172b724
  | 7, 27 => 0x9db3b2ca9d94ea5e9d7261319d6834e89d5e24d09d2c109c9d1eedb49d1cd3b69d1992669d12b76f9d1299bd9d09b6859cf576d99cb6c4159ca0039b9c8c7f2d9c7b377a9c6c5b109c5450049c542b6c9bd8e9f99bab27c59b9baa649b8fb2109b78c7539b7673659b680f909b56ddee9b31731c9b0e5f319ad489639abc16a09a9a9c9d9a8db0ae9a61f4169a5d01ff9a552cae9a53094c9a383f6a9a1ae87b9a06c1399a057c5799ed0e1c99eba47299d39a8b99c2e0bf99a96ef699a7df6a999572f6998ff08099890587996864149964da9a994f0535993fbe53993a630598f6b6c898ef890998d142879886f9ef988348d29878f881981f8bc49810e8aa
  | 7, 28 => 0xa2febe36a2feb719a2ed63c6a2d7f20ba2d4b0bba2d128c4a2c6791ca2ac0e11a29e7d11a299a634a28cf627a23591f7a209c314a1d88848a1d49452a1cdfa4aa1c4a359a1bba7cca1af4b50a17419bfa16f16eaa147638ea13bc272a113d58ea0fc0317a0ea9daaa0dff563a0d8e4b1a0c97d86a0c6f477a08300a5a02cd5eda020cf0ba01da061a00494499fe74f3f9fdbda659f9ed0dc9f8d98769f73db939f7086619f62832c9f473ef19f28fb8b9f1f2f9e9f0120089ef5815a9ef135449ee33ce79edd66de9ebf4db09ea3e3e99e7e74ea9e71833a9e5600c89e4b06549e3579fd9e28e6169e1e2fe69e176ecb9e103f359dede79d9dcef8f99dbfc3e4
  | 7, 29 => 0xa9cc75e1a9c9db72a9c19100a9b9bcbfa96ea61da964a337a954f54ba92d2baba92d13a9a92cf8e1a9287ba8a91b56bda8faef52a8c8c70fa8b65b9da8b2df49a89574a1a86d1129a868787fa855b37ba84c7657a80d0559a7f0e008a7dcc229a7d2568ca7beda6da7ac2d15a7a959eca7501816a6daaecca6d67604a6d6275aa6b7216ca699e0a7a6971700a67bea5ba6572f44a5feb2c4a5efcd55a5ecd2b1a5d9f735a5d3210ea5b70c88a59c86faa596f8baa5905320a54ce8cca4d55030a4d3afe8a4cde5cda4c9cd0ba49e2640a496e2b8a46037bda427ce25a411b0a7a400d09ea4001112a3f43a8ba3c6529da39daa41a399d6f6a359989fa3120dc9
  | 7, 30 => 0xafa095e0af95b2a8af7d8e39af7c2f46af778b0baf750a15af607fceaf52cb6aaf4ca8e9af2541fbaefb7690aef18a41aeb1f0d4ae576259ae42d19aae34a141ae322b3fae261604adf88a58ade460c9adc0bf04adb6327dad97e07ead71511cad5428b2ad3a037dad0468fbacc2a15dacc0e7a9acbd1471acadb6c1ac9d4b7eac942925ac8c4250ac65e7a8ac5bd2c7ac52b293ac523555ac2d1129ac16f3faac124d99ac0f5dc7ac013418abdbc5feabd1ae2fabc92984abb50135ab95d520ab951a5aab8d39dcab739c09ab5dbfffab5b74a9ab47dc4cab392a54ab2b35feaafa63baaac12804aa9420a4aa7b3ef3aa5056b2aa200ceeaa1d5a1ca9cf8fa6
  | 7, 31 => 0xb50de9bfb50cda0bb50a61c8b4dfba77b4d2b738b4c678f3b4b13997b47b05edb47928f6b422a4b6b4098ec8b3e0c6e7b3dd09e5b3bfe351b3b074f7b398956eb374fb76b35a91ceb350a29bb34acaf8b32dd002b2e6f780b2e488ceb2df2d80b2de4f3db2cbb00fb2b73e45b2b0923cb2ab3aa7b29efa65b28eac9cb2754e97b256d965b2155eeab2115aa0b2050e1db1ea7882b1e2c690b1a32fb5b1935d20b17be717b170af62b12eba5eb123c7cdb1225d74b0f9b8a0b0b93c27b0b75cd8b096b845b067c973b05ddf64b044a1abb03607c1b01f7f16b00c6a26aff6235baff3f7a7afeeef04afc067caafbdde2cafbaf55fafb28417afb0dd90afabdab9
  | 7, 32 => 0xbabc7905baa2c51eba97ccefba8f6825ba7e2584ba27dfd6ba1b9cc9ba0ae387b9b52887b94cd0e8b9375b9fb9373e31b908a40ab9012b50b8f1c043b8d73c9cb89cf869b89c9b0fb89a4bd5b893aa48b864182bb84bc6d0b846c6edb8328c42b8160f6db7d46b43b7c8b347b7ae08a2b7abe818b7a1f54db78e6097b787051bb777c4cfb7709ca2b754e947b74e533db739b4d9b72bcdb7b710088cb7071ed1b6d0dfbbb6c626e1b6c19e31b6b6cf90b690892eb678c9cab6584a1db6149251b5f12616b5c738d6b5c72fceb5a4d64fb5a276e4b5a174f8b599ab0eb57b861fb56e394bb55e57c8b55bb435b558a759b5582c3eb54488cab530286ab51290e2
  | 7, 33 => 0xc0666588c047c27ec041c7febff9f808bfec3756bfe2099ebfd91259bfba5442bfb78c9abf96f89dbf7ad17dbf3fd4d6bf3f0888bf1fe768bf16cc31bf127549bed35d5dbeb18fb5be66af3bbe455becbe3befbebe3316a8be106f4dbdf2ee1dbdce535ebdc78934bdb67b22bdb112e4bda6d551bd8f8998bd816734bd7c0a4ebd7b3ee4bd71a336bd67066dbd482c64bd339cbebcf6d852bcb82618bc98177ebc8f5deebc8cd5b6bc7cbc86bc62989dbc53f60abbe8538dbbe2090bbbdb24e1bbc864ccbbc40b66bbc3745abba7e2a8bb907953bb89f185bb77a7e4bb45ae94bb3dd324bb3418a8bb0557aabae7df74bae4bf4cbace1b3bbac6341ebabe8c3a
  | 7, 34 => 0xc490a242c4852277c48290e4c465a25dc463f80ac45af3f8c4497720c4484cb1c44606acc43be9b6c42598aac4198dc8c40fef96c40ccf2bc403ad38c3ede37cc3b5201bc345d5f9c3418c63c33e8f23c33e592bc3325963c3246cf4c31dbbbfc3163670c313fc70c2cff149c2b50eb4c2b02354c2a9caabc2a30e25c295c503c290d2b4c28dedf6c25696b2c24e5a2fc2491fecc21db6f2c219e298c219a844c1ef4465c1d7e97bc1d2ac37c1a9f9e5c1a7f180c1977e3bc18f7aacc18d666cc1894602c18604b2c17e92afc1609695c15ab574c15413e7c148890ac132c639c1275bc5c11c134cc0efa7cac0eda9cac0c99b53c0b3447cc07d6351c07bc497
  | 7, 35 => 0xcac3a190cab28e00ca9d12e7ca9be243ca5cb037ca4f4871ca413250ca3efc4eca3cff01ca31ef17ca299d24c9f7080bc9e741a6c9dbe0cfc9bb3a42c9b8d592c98e3e2dc945605bc90df1b9c909674cc8f9ad78c8c84686c8b49109c8a2afbdc871f6cbc861f688c8605c18c84a9a33c8064942c7f61b65c7e6de3bc7d6f5bac7383d11c6f4f36dc6ea729bc6db6c58c67ed741c66834e2c639282cc627700cc61e73d1c5fce653c5f95e5cc5f8d7a5c5ee5549c5d810bac5bbbe75c5afee9bc5a1fce2c59e4248c59b4121c5809079c577fa23c57678aac5687563c56630fac55a2346c53d2625c537b917c537b708c5321e52c5186684c4c92326c4b92c15
  | 7, 36 => 0xcf64d7cccf4d4a37cf03fb04cf007eb0cefcf6b9cedc42dacebd4ff2ceb75b5dce8b308dce860bb7ce85770ace80a2d6ce7c4248ce6cd0a9ce4b99c1ce3ec4abce229952ce2061b1ce143b7dce135fd6ce08cc85cdf549fdcdd1fc9ccdb5eb8acd886acdcd846b84cd6bcaf0cd679067cd3d5fe9cd2dcdf1cd27f3c5cd203388cd1e72efccfe52ceccebd7fdccccd2a2ccb0237dcc8bc1fbcc88d239cc758876cc700e40cc6737a0cc669e25cc6544b9cc496e56cc493475cc478247cc446739cc34ea2ccc057ca9cbedf5bbcbc5e90bcb8678e9cb82671bcb8040fecb7a328fcb4a570dcb214f4fcb176c72cb1388dccb03894ccaf61bb6cae3e5e9cad384d9
  | 7, 37 => 0xd40d082cd400d373d3e96be5d3e17c61d3d7d611d3c73abbd3bf3db6d3bef083d3beedddd3b1d570d39c51fed39c40ead3984e2ad393ee78d3885ee8d3827ed5d3628d8ed321735fd31ed56bd316e6c8d303e4a1d2f57a52d2c617f7d2bf91f9d2b771aad28a48fcd275bea4d2514c02d24a3b68d2239776d202a09cd1f036bad1f00881d1d9204fd1b12bfdd1a91410d16d7dc2d168923cd140a754d12d17d1d124ce39d10f2d3ad0f9b3c2d0edb2b5d0e8f49cd0e5aa67d0af28cfd0aaf3fad0aad1dcd0a2f2ecd09fe83fd09f043ed06dac55d04e8caed045cd86d02833bad0100f4bd001ffc4d000c238cfe00e55cfd87c68cfb91ec9cfaadc3acf7d6142
  | 7, 38 => 0xd92f797bd92e15f4d8d973fcd8c49050d8c02ba6d8b3a6c1d8a81123d8726130d8708d07d8465216d818a4a0d7eff94dd7d96f2fd7c7e918d7c464a3d7c0e84fd7b78622d7b762f6d79fc674d755e02bd74fbb92d74b9fccd744fe3fd739dc77d72631afd723b091d7122fe3d71006a7d6ecf6dfd6e62819d6d19409d6cee20ad6ab4168d670a0d3d66adc9dd66a4724d64c5e49d63b187cd6377cd4d633f60ad63069a2d6076318d6037abbd600ba5dd5fe0f03d5dd21aed5cdfea4d5a388bad582a74bd57fef5cd5723b89d52c3a82d515bb5fd4fca1f7d4e71ac7d4cce216d4c81b18d4a41cafd4a27a0dd46da0e1d457b6c5d43ee6d4d42dbc0fd42cda16
  | 7, 39 => 0xde50faa1de4f25d3de0c226bde096a95dde30552ddbba01fdda7b50cdd749ccbdd746627dd5f9754dd455094dd2554b7dd1950dedd12088cdcd3cf97dcc2863adcb7d5a5dcae06e2dc9f5b07dc7f5a22dc48edbadc40dd8fdc2f9540dc198727dc185a64dc16dd87dbef145fdbc2816ddbbe72bfdbbbd8b2dbb49797dbb380bfdba99926db8e4ec6db8828b0db80ec10db57c61adb42a050db3e4505db2e107ddb2d59dedb2656a1db15bf14dafbac7adaf9a3fcdae8fa02dad63e3adacbd15adab07220da9b2f8cda9839bdda706628da6b6eeeda208f12d9ec8cf9d9cf96d9d9c529f5d9bea2ced98c9dbad969bdaed95f6dddd9541a87d951f17bd94f2bf0
  | 7, 40 => 0xe3a64fdee3a2571ce38db4d9e38693b2e37b7936e36cade1e32084a6e31ee36be31ab5a9e2e1e75be2dbfd61e2bad37ce2a5312be293de15e28e07fae26e299fe2443485e23069f9e22c6feae2279065e2269ec9e2225662e1ed1569e1e899f6e1de88a0e1db0a1ce1a18727e19c86b9e18ee4d3e14ed034e13de105e13c0a65e13b2f97e123dac1e11b01c6e0f8803fe0efbecce0dd078ce0cf0ae9e0b5db1ce0a2eb0ae099d8cee062fcdbe05bc80ee02fe6a6e02ea024e0277a65e0268d43e01c9ac7dffcea8ddff0c459dfe41a30dfdf8bdfdfd7dfabdfc005fcdf7e4a35df6f9a27df5840d7df565032df358e02df2ab0c3deea97d0de8b973fde6cf44b
  | 7, 41 => 0xe824142ae7e545a2e7e1bd1ee7d97a98e7d186bee7cf96f2e7ce666ee7c77049e7ab016fe7962871e7911db5e776c717e772088ce7640347e75ca57ce74bdd42e702f557e7014dfae6e25abfe6d0fdd1e6cadd8ae6be85d3e69d1a69e690109fe66db7a9e668c321e65905a8e6422b07e603d098e5fdd998e5eb0704e5e99108e5d3c32de5d309aae5c79adee5ae792ee5abbc3ae5a54dede59bc692e574d706e528c86ce523c675e500e72fe4d7559fe4cb9d88e4ca4778e4ae3a4ae49d734ee48f85b7e485ba91e482eb0ce4802607e47c4251e459506ae453c108e441dd62e43dce63e42b306ce3e840e8e3e5fccbe3d9d697e3d628b3e3ce679fe3c57f71
  | 7, 42 => 0xed4a3ecaed1ba3cfed145c1aed0e748aecdf4bdaecdbbd2aecd6a87fecb0f16ceca061deec48cf8fec319ce4ec1a5c24ec18f9fbec0c0acfebea2dceebe9a055ebdb1f48ebc4faa1eba62559eba373cdeb8a2c20eb8207cdeb7388ebeb693e5beb50b2f4eb477ce2eb4332a8eb1ba777eaf3ab7deae07d5bead661aceacb7e44eab89a10eab87239eab46117ea9f905bea86bbddea81bbe9ea5ac554ea4dbb54e9fc7404e9f35729e9f30323e9e44460e9d6bf0ce9d2a346e9c8c069e9a35f3de99d712be988f496e984d8d0e96eb876e9615dc4e95de944e91b2ee3e8eb90d0e8e6f6e2e8bdf12de8b96856e8a949e0e8a85c02e87e4c4ee83f33b2e82947f4
  | 7, 43 => 0xf19ff405f1965d7af180fe26f14c2303f14b7804f12ba328f10f8f43f0fa7973f0e9b193f0e3d644f0ca90eaf0c94cbff0b3f493f0af8180f0a4b23ff0a226bdf0a15c78f08ed00df05a6807f0497d27f042d506f01d0f1bf008d9a9efeb3a30efd50b66efc08131efaa685cef9d6152ef8b692aef7bc3b0ef55f99cef505835ef2bee39ef1f004cef08c131eefe3d26eee42dfdeec41471eeaa9cb3ee9f484bee604a92ee5ea42fee5c41c7ee587d50ee4b3756ee3a64e7ee293e05ee232b98ee0f2c2aee090cfeedc161b4edb5ee6dedb54efbedb4ffc6edb1d2a7edaa811fed9e5d65ed8889f2ed853575ed828e9eed7f06a7ed784389ed6c2a85ed565736
  | 7, 44 => 0xf7aedcd5f7ae3510f7a652a3f778a92bf771dbe4f76bee8ef766e720f7610cd8f7481018f72f5007f72cb833f71cb87af6c39d6ef6be1b59f6b5523af68ac326f65f197bf64e45d9f642f83df60ee08cf5ef30d3f5aa601df5a8419df5a78820f559bdaaf55246cef5353541f51b9b1bf4b52652f4abbd70f4a87c20f49dd205f494a606f48dc47df47c8197f47418e3f4668ef8f43337e1f4328f65f4264e6df4216b0bf40ddffff3e928d1f3e65ab9f3c522d2f39b7bbaf2f19ae5f2d5091bf2cfa4faf2a68522f29d48ebf270447af264f621f2536c16f234ecb7f22e71c8f22a66b7f2086d66f2059845f1f919cef1ee5b8bf1deea0af1d41850f1a5a1bd
  | 7, 45 => 0xfcbd0637fc8ae343fc792c06fc6db308fc67ec09fc5978d2fc29c4fafc09642efbe72895fb9fd784fb914d86fb44f4a7fb449628fb28c0b0fb1d43cffb1aa348fb0291e7fafe024efaf72a31fad35421faa06856fa77f12afa73d564fa6d2ca9fa6b5027fa0eb0fffa03ea7bfa009b7ef9f3480af9deadd5f9dc8960f9c7130bf9b12052f995f7cdf992519bf986b781f9573119f939f38bf928661ef926833ff906bdb1f8e4b3acf8c94348f8b68fc1f8b11fbdf8b10098f89ec72ff898d06bf88aecd1f86e9ce7f85763bff853e3f6f8534844f84907b6f8452433f802f1fdf7fd7f57f7f76d16f7db01daf7c7322ff7bb82e7f7ba4c32f7b7c216f7b43823
  | 7, 46 => 0xffed5e5cffdf9f6affd52eb8ffcacdf9ffa6754eff8e5b83ff8e117aff6babe3ff68985bff5f177aff3d0c90ff3a73d5feff169ffefc7330fed7e13afed01455feb05e48feae41b9fe8323fafe3e28e3fe2600bafde618fefde4a316fdb3b671fdacc1effd9c6aa0fd8d0b63fd77de46fd701dd3fd461090fd3b8b21fd1fbb84fd1521c2fcd81474
  | 8, 0 => 0xadca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a6775ad0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a3509362f25090539cd08ff991c08f35af2089092cb088e2d480833f08107c4f17b078c2302074f616d074f5184072f7f9a0703f3cf06f8520306e1b524069910f8068a0226068504fc0681adb40611f02b0542e9eb04d9263804c06354048b09aa04782a16040b579703c5ab72039fa6b5034fb32f0335e21d030b9f2e030285c302c61e3b02b2e7c002aad2c5029f3d03025d084f02364b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x143b447a13f1825713e03d4013d5d67113b9b29913a622901398ef50137f559c13741cbf136e7e0313525e14133beb4813172ba71306919e12dcf80212afea6012859ef0127e084312621fea12125046120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930ff72b020fd78a7a0fc3b1df0f8b0a810f6354fd0f597a970f3fa5900f3ad1d20f3808bd0f0eb80d0ebf39420ebc67fb0e6e27760e5087eb0e1ba54d0dcb36fc0dc84fe20dadfa5a0d7d6c860d3268a60ce9471e0cd5cba30c96cc030c773f860c61d3620c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bec28f30bb540450b060931
  | 8, 2 => 0x224ab559224177ba21fceae32192b39b21746136211ed87820e76f1520d7c66920d53b2f20d44a15209f6777207f55312073dbac1fdcceb81f6c42e51f598dcd1f233dd11f1de2f31ee09f861e6c691a1d6cc1251d29cf891cf51ab41ceb37d71cca14431cb620801ca7503e1c726da01c4f9d401c429a3b1bfa5e071bcad3701b7a5e6c1b2c93f61afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e19d9378519cec22119adf71319532120194af0fa191da051190c087619056fde18f6971718d249fc18be3e0018668b02182316f117d0b1b817beeb92179e92531795e897168f19c1166078f415ecdf7b15c9f8f41526407d14e4c63814d87607
  | 8, 3 => 0x2d616a342d5db3a82d3767d92d0125432ce98a792c76797b2c54b4db2c1b908a2c07c3d52b7606152b6edaf12b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a709c152a68cb132a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e229ad3a94299e18fb292cd5a028f77bf628e43b1e28d33cda28c93b4a28775138286ba29d283e128927b71d74279ef9052770017727335ae826e82b01263c19f42629e4ba2617efd52603f20d25c7729b2592bbe8254a64ef25050bbd24bbdf5924b7414724582c842406283b23d66c0123d4433c23c8f7f123c3d3e62386ef39237cdf7523511c7e2337f35b22e9472922e2f89f22cbe4a52272cfa3
  | 8, 4 => 0x38066d96379bce51378e462f37839df337599ab23758d8c136c21e2336b8da2f36703f8936650291360eea82360b263135fd664935d682b235a63ddb357b3705351f28e73517af4534f2412834ee810e346eef69343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a62632ebe77732d3b47832c6f13132b0d2f13281b02f327bf05332624d2e326090e23242a89b321af59831fa58a831f62cad31e4c1ee31caa44b31a90883316461b031579351313616a930f8a76830ef0df930be63352f407caf2efb36e42efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812e33970b2de250752dc2dfc42d964cd22d8fa4172d85324f
  | 8, 5 => 0x43a7e3b54340ea8c4328eb01431145a44273a13c426ce24242315488422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b41270551411db98440c24e1740bb7374404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f565a033f3c68383f236fb03f22939f3f2081f13ea9d6383e8e344a3e70b6583e26646d3dd5d1c13d79f0be3d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c5a87423c1a0eb13bef7fd43bec44403b772aa23b6409d33b6203c23ac240543ac0c3fa3ab903833a9b4ae039fd135939b5888339a231d33969f3d63958a0f3394fb8b4393070e1392c4c5d38fa1ff638e1339038bf936638b59803
  | 8, 6 => 0x4fd860234fd261444fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ea4dd984ddd2f934d8b8bdc4d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934bb054c54b8cf7014b8bd0864b7de2204b68370a4b1a6c944ad6c4c94a80849f4a3e124249d14abc498803884982a83a493fdda9490f85aa48f2133348c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf4750e8494747e7a84732c7a147311ff74729fcca4719203d467d24f346710d20466ebc01465f8381465611ed462e36a1460f732745f2116545c4a49d454ab35b451c491b44cc331244a1f9124464ac9d44542e9c443d19be
  | 8, 7 => 0x5c0969285be0a0df5bbbe13e5b642e405b5f44915b104e755b03cc9f5aec5f875abc8ed05ab1743c5aa50f235a718fc25a659f515a5db14f5a3189ca5a07587a5a04d7e259e3bf5459e10fc759ae262458d9d41758afec955843cc14583fe4dd57fe302e57897d1857273c375709eed657071c3856e8bb2356cab36256bc14ea568219115628883b55cccda355ca6f1f55802c59555817c955432b30551bf51d54faa4b654e7127f54acda40549491a2548865cf547a381d5459f5dc53af9a6d53a138d55398c6f2536d36bc53203740530624a652f4ce4052d9dbb352c743405288adbf528778155259d3f6520cb61851e8ca4851b693ab5146eedb5132e2df
  | 8, 8 => 0x657e3cb1655ad617653f837665386bc5650d0185648b31c7640b0b2163edca6b63e0daa3637cf86f632f3cb5632cf89862fdb38362ece91062e4a82462df2e226256236e623d59bb61ef8f4561ea5a3f61cbcfb861c4ca0961aab76f619d587e6176ff9361705634615fcb71615cecf961437d3a611f4c956119ebcc610435b360de9ed75ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0070025efb95e65ed814615ec4e5225e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d5a6afc5d2be6265d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c4f4d0e5c240b335c19f3645c09abb4
  | 8, 9 => 0x6fed42076fe72bac6fc605806f18262b6efb5b9c6ee24f846ecbe70b6e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c3fb0cc6c2af9786c236a166c21c35c6be756ea6be59fe46bdfc9916ba5f3e66ba28d866b6945db6ad2bbe86ab65cf36aad1ab56aa615616a37693269f4777369dfb63469a020e96990f250698745fb696c7d4d694327da6905f1de68cac9576820446d6810f87c67c38335679d2e7c6718f764670c27f966a83bea66a00faf66963696668492776633c4bb661c891c65ac0cb865a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0
  | 8, 10 => 0x7a32246e79fcbc3979eed83c79eac4a479e4cdcf79925e63796de2c778e8b0d578bbf1df789c2ad678684b4e781bbe8877f911f877e7dc9d77d546257780824677666fac7761408c775fe21d771805597703944876f5200b769239d8767fbeac7656ba3b7610422375ae762f75a3384475799391755088bc7546e97a7506df3b75001a6b74b531aa749a9120744b2fc67433b9e77432ac4a74202eff73f5bfea73f2d57473d8428573d6544573c806ee739aba4d736600f472f0848b72de8bd972ddcc4d7265fc277261ed79724be98d723112c271e3484c71d18b37716e180b712eded37124643070c409cc709f29e0709007b3700d6a296ffb47d66ff842d2
  | 8, 11 => 0x8166b812814eb2438135f7ea813494a080f8674380bf2f298096d1e380761e008065600a805cdfa18059a2528040ebe58033a9f38028538a800163fe7fd0a08c7fc58d287f4e6f717f4caa8d7f3218677f07cb617ee8f9c37eb1fcf27e66cd0b7e64327c7e5546467e439ce07e29b6107e29734e7e22d36f7e1a41d17e1902957dbe67387d7af2fe7cd1c3137cc8d37b7caee35a7cacc4a47c6b15987c5cd0ed7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b2665c67b0689127b0410d47ae5581c7adff66a7a915ed17a8977857a7d51517a72d5957a71e2597a4a86af
  | 8, 12 => 0x8d7d2b808d7050208d6196138d3fc2168d2ca4e58d217f1f8cf9d90f8cf5db518cac0e998ca08ee28c39ef2c8bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b313f378af104c38aebb8cd8ad60a1f8abc432d8a80765f8a59084f8a4c21108a31c0758a2c30a9897f98c8891d8b73890870db887fc317887d9a7e8836d17687d44ae6878f7c00878bfb77873abcfc873a781287229b29869920c38679d8ee863e8dca862c0e7885e9baae85618e7784a4eb09848e733984833e2e847427a684554d61843c13038429fe2383f51b8583a7510f838f11738379858d8335bccb82d244e082af41db82912c538245fc6c81c436db81a96b4a81825f16
  | 8, 13 => 0x9856c76d980b978697ac487c9749932f973ed5bb973e1753971b78fa971b0b0c971576b396c7ac3d96bfd52d969dce769676bde99631d63d95f6170295dafd7595beaa3695b644f095a5e4029575775e9510fdda9501a08594ba15be94964da3946db52f9430861d93ef512a93ed392e93b4f316936e5d7d9354b5ac92e0a5cc92b76c1d9292db56925f47ca92586433924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090e1f93d90ca03d590bdf75290bb5efa904481bd9016997d90063eec8fd5b8278fb8059a8f7e85b78f76f72b8f532f108f07ff298ed83cbc8ebfc4d98e9eb3de8e8a72468e51afca8dbb17a38d8d8c8c
  | 8, 14 => 0xa445f1fca3bc95ada390573ea381d7eaa34944c9a2dc573ea2bcd0bba2b5914ca2ac0e11a2856c09a2801d8da250b03aa22ad984a1f93924a1b7ccb9a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f796eda9f7083209ea809f79e937c8b9e7fde839e71833a9e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b9bb69d5b548d9d4346a79d1eedb49cf57c319cc887c49c702a6a9c5450049c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb1559a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d899b0d3c29980045f99563c299953801d98a02c33
  | 8, 15 => 0xafe6373aafdf0f0dafb0dd90afb0ccd5af22ab5caf18598aaedf1bd4aed3962eae42d19aadeac070ade478c5adb40031ad59fbe6ad3efc7bacfa78fdac857047ac0707d9ac040c56ac03c689abd6dc81abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa179779a9dcb0daa9167427a8a06769a89c5e09a87d0737a854886da850758ba82ce72ba8249728a7d6ccb2a7b6a8d1a7b45779a7451c10a7325707a6c36e48a69ea38aa641cd3da6132c8fa5efcd55a5bb94fba5b90342a5979a20a54897d8a4f402a5a4df6420a4c972f6a4bc5e18a493f4f9
  | 8, 16 => 0xbcb47917bca839f7bca76cc7bc61b383bc2f8825bc1bf5eebbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071b9a9397fb94a71c2b917cd8fb91526ddb8fca74cb8a6039ab89f86c5b89cf869b893fc46b87c35b6b816bc4ab7f3667ab787051bb777c4cfb7709ca2b7304f88b6e81122b6d8d75bb6c6f64cb6b87180b6ad522db68da774b64c94f2b54ee1f2b5416367b4c678f3b3a73663b398956eb36f1e86b359fd8cb34acaf8b3491b5db3294770b2fefee4b2eae545b29d1a79b2840b19b2716118b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13b12b8a76b1209a82b0ba412eb074c118
  | 8, 17 => 0xc8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7b2b977c78ef939c74fc98cc749d4ecc6ff1725c6fce2b0c665ab70c5b466f5c5abd77cc5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc520b378c50d2899c4fea445c4c3a943c4852277c44606acc439c78cc401c7bcc3fbbc62c397ce49c35c2706c33e8f23c31a71ffc2f82f95c25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c18d666cc1666d39c1162fb5c0b1d38bc05ae385c01f313fbf932072bf344d4bbea0b357be91cc00be9151c1be46a967be3cff8dbe33af47be137c31bde04f65bdadf2e6bda79e73bd29a123bcfc50b1bcfa3e40bceb6ddd
  | 8, 18 => 0xd4e71ac7d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3803890d33a43c5d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed2239776d220727dd2093797d18f0176d170931fd157a9bfd134612bd0cad57cd0c5d5bfd0a58c92d0198869cfe6e6c3cf7e006acf3c511ccf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd3d5fe9cd27f3c5cd087d4bccf611f9ccc2315bcbf8a2e1cbc2a3a1cb9ed109cb56f0a8cb510693cb4cccc0cb4a5d35cb0bf4d2cb078035caff024acacc134fcaada87dcaa8a944ca6f605dca61dc07ca30b375ca247a61c9eba3e0c9723d2ac95ae30ec954b4f9c9544dabc93813c2
  | 8, 19 => 0xe18cd7c5e17f6a1ee15a8946e145aa89e1424fc0e11b01c6e10884fde052c65fe02ff8c6e00c7aa9dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfae7212df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc73032bdc400327db9cc1d4db22e5a3db1f1e4fdb1011a3dacbd15ada67937eda3e4308da3bba91d980a4dad965f631d92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d70629ebd702bf77d6d9413cd64c5e49d6069045d5a17579d56e1b5dd56a2110d553ab03d54d50f2d513ef94d4faffb6d4f48d21
  | 8, 20 => 0xee604a92ee43f5cfedd61869edaebc5ded529dd5ed4cb68ced407379ed235708ec49cb77ec02065cebbf6fd7eb9a0147eb96dffceb937f53eb6e52dfeb693e5beb5d2db6eb2abf7bea5ac554e9f35729e9ece1f0e9c11186e9b49d18e9b0e5b2e98d012ee98519f3e955a311e90c618ae8b74285e857eb01e815afe5e7b46f4be7ab016fe7a23e5ee79942e3e7919837e7484ecae6e25abfe6c9add1e6b6c017e682d354e646e807e642a797e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e444d4e2e42de242e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1
  | 8, 21 => 0xfa551912fa3b72c5fa15893bf9eda84ff9cf5244f98822def98187cef9305a69f88aecd1f886cad6f8213c27f7e6f7f4f7705476f76ac41ff6ba45b7f6b1a46cf65a6128f60d202bf5fca222f5d284e5f5b7f4c5f589f083f50052a3f4ea3e47f4e5aef1f4c26ffbf4abbd70f4a87c20f43ab31cf42ebc7ef412b20ef4063ffcf3f7ad9df3e99500f3481209f2d80fa1f2d2750bf2b86089f29d48ebf284aa95f2721ab8f2355aabf2301733f1c13b9ff1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf11ca230f0fd7c3cf0fa02bdf0ca0198f0c94cbff09d6ea6f09436cef02010b5ef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee9ef714ee7ae469
  | 8, 22 => 0xff6babe3ff4ee851ff42f187ff27f417ff26a433fea82cddfe4a5a22fe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc481500fc1715cdfbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb28c0b0faea3f8cfad91c3efa8ae9a3
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb34acaf8b2f317faac905a35aa83b7faaa179779a4f402a5a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffffffffffff0000000000000000ff000000ff000000ff000000ff000000fffaf0f0fffaf0f00000000000000000ffffffff00000000ffffffff00000000ffaa0000ff000000ffaa0000ff000000cc00cc00cc00cc00cc00cc00cc00cc00fffaf0f0fff0f0f00000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00055ffff00ffffff0055ffff00ffffffffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c0cccccccccc00cc00cccccccccc00cc00ffcc0000ffcc0000ffcc0000ffcc0000
  | 0, 2 => 0xfafa0000fafa0000fafa0000fafa0000fffaf0f000000000fffaf0f000000000cc88cc00cc88cc00cc88cc00cc88cc00ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000fffaf0f0fffaf0f0ffaa0000ffaa0000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0ff00cc00ff00cc00cc00cc00cc00cc00ffaaffaa00000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ffaa0000ffaa0000ff000000ff000000ffffffffff00ff000000000000000000fffff0f000000000fffff0f000000000ff00f000ff00f000ff00f000ff00f000
  | 0, 4 => 0xcccccccc00000000cccccccc00000000ffaa0000ff880000ffaa0000ff880000fafaf0f0f0f0f0f0fafaf0f0f0f0f0f000ff00ff00ff00ff00ff00ff00ff00ffffaa0000ffaa0000000000000000000033333333333333333333333333333333fffaf0f0fffaf0f0fffaf0f0fffaf0f0fffa0000fffa0000fffa0000fffa0000
  | 0, 5 => 0xffaa0000ff000000ff000000ff000000fefaf0f0fefaf0f0fefaf0f0fefaf0f0ffaaff00ffaaff000000000000000000f0f0f0f0f0f0f0f00000000000000000fafaf0f0faaaf000fafaf0f0faaaf000fffaf0f0fff0f0f0fffaf0f0fff0f0f0fafaf0f0fafaf0f00000000000000000fafaf0f0c8c8c0c0fafaf0f0c8c8c0c0
  | 0, 6 => 0xfafaf0f000000000fafaf0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0cc88cc88cc00cc00cc00cc00cc00cc00cccccc00cccccc00cccccc00cccccc00ffaa0000ffaa0000eeaa0000eeaa0000fffff0f0fffff0f00000000000000000fffafffaff00ff000000000000000000ff00ff00ff00ff000000000000000000
  | 0, 7 => 0xff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc00000000000000000000ffffffffffffffffffffffff00000000ff00ff0000000000ffaaffaaff00ff000000000000000000fffafffa00000000ff00ff0000000000fffa0000ff000000fffa0000ff00000005050f0f05050f0f05050f0f05050f0f
  | 0, 8 => 0xfafafafafafafafafafafafafafafafafafaf0f0fa00f000fafaf0f0fa00f000fafaf0f0fafaf0f0aaaa0000aaaa000000000000ffffffff00000000ffffffffeeaacc00eeaacc00cc00cc00cc00cc00cc88cc88cc88cc88cc88cc88cc88cc880000ffff0000ffff0000ffff0000ffffccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 0, 9 => 0xccccccccc8c8c0c0ccccccccc8c8c0c0fffafffa00000000fffafffa0000000033ff33ff33ff33ff33ff33ff33ff33ffffaaffaa00000000ffaaffaa0000000000ffffff00ffffff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffefefcfc00000000fefefcfc00000000c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
  | 0, 10 => 0xf0f0f0f0f0f0f0f0fffffffffffffffffafafafa00000000ffffffff00000000ffaaff00ffaaff00aaaa0000aaaa0000fffff0f0fffff0f0fffff0f0fffff0f0ffaa0000ffaa0000ffaa0000aaaa00000055ffff0055ffff0055ffff0055ffffffaaffaaff00ff00ff00ff000000000000050f0f00050f0fffffffffffffffff
  | 0, 11 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a055555555555555555555555555555555cc33cc33cc33cc33cc33cc33cc33cc33ccffccffccffccffccffccffccffccffffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000
  | 0, 12 => 0xffaaffaaffaaffaa0000000000000000fefefcfcfefefcfcfefefcfcfefefcfcfcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaa00000000aaaaaaaa00000000cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 13 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff0033333333cccccccc33333333ccccccccccddccddccddccddccddccddccddccddf0f00000f0f00000f0f00000f0f00000
  | 0, 14 => 0xfafafa00fafafa00fafafa00fafafa00ffffffffffffffffffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00ee00ee00ee00ee00ee00ee00ee00ee00fafaf0f0fafaf0f0aaaaa0a0aaaaa0a0fffafffafffafffa0000000000000000f0f0f0f0f000f000f0f0f0f0f000f000ffaaffaaff00ff00ff00ff00ff00ff00
  | 0, 15 => 0xcccccccccccccccccc00cc00cc00cc0000000f0f00000f0f00000f0f00000f0fffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00cc00cc00cc00cc00ffaa0000ffaa0000ffff0000ffff000005050f0f05050f0f0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffaacc88ffaacc88cc88cc88cc88cc88
  | 1, 0 => 0xaaaaaaaaaaaaaaaa0000000000000000fff0f0f0fff0f0f0ff000000ff000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0ff00ff0000ff00ffff00ff0000ff00fffafafafafafafafa0000000000000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffff00ff00ff00ff0000050005ffffffff00050005ffffffff
  | 1, 1 => 0xffff0000ffff0000cccc0000cccc0000fafafafaf0f0f0f0fafafafaf0f0f0f000000000ffffffffffffffffffffffffffaaffaacc88cc88cc88cc88cc88cc88fafaf0f0fafaf0f0c8c8c0c0c8c8c0c0fa00f000fa00f000fa00f000fa00f000fafafafa00000000fafafafa00000000fff0f0f0fff0f0f00000000000000000
  | 1, 2 => 0xff00ff00ff00cc00cc00cc00cc00cc00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaa0000ffaa0000ffa00000ffa00000fffafffafff0fff00000000000000000aaaa0000aaaa00000000000000000000fffafffaf0f0f0f0fffafffaf0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffff00000000ffff000000000000
  | 1, 3 => 0xffff0000ffff0000ff000000ff000000fffafff000000000fffafff000000000fafafafafafafafaf0f0f0f0f0f0f0f0ffffccccffffcccc0000000000000000ffaa0000ffa00000ffaa0000ffa00000ffff0000ff000000ffff0000ff000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaa000000000000000000000000
  | 1, 4 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000cccccccc00000000cccccccccccccccc0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fffafff0fffafff0fffafff0fffafff0aaaa0000aaaa0000aaaa0000aaaa0000fafaf0f0fffff0f0fafaf0f0fffff0f0
  | 1, 5 => 0xffff0000ffff00000000ffff0000ffffffaa0000ffaa0000cc880000cc880000ffaaeeaaffaaeeaaeeaaeeaaeeaaeeaaaa55aa55aa55aa55aa55aa55aa55aa55ffaacc88ffaacc88ffaacc88ffaacc88f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaa8888aaaa8888aaaa8888aaaa88883333cccc3333cccc3333cccc3333cccc
  | 1, 6 => 0xaaaaaaaa88888888aaaaaaaa88888888ffffff00ffffff00ffffff00ffffff00ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffaaffaaaaaaaaaaffaaffaaaaaaaaaafafaf0f0faf0f0f0fafaf0f0faf0f0f0ccccccccc8c8c8c8ccccccccc8c8c8c8ffaaff00ffaaff00ff00ff00ff00ff00aaaaaaaaaa00aa000000000000000000
  | 1, 7 => 0xffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaa00000000fffafafa00000000fffafafa00000000ffccffccffccffccffccffccffccffccfffa0000fffa0000ff000000ff000000ffffffff00000000cc00cc0000000000ffffffffccccccccccccccccccccccccfffafffa00000000ffaaffaa00000000
  | 1, 8 => 0x5ffff0005ffff0005ffff0005fffffffff0f0fffff0f0ffff0000ffff0000fafa0000fafa0000aaaa0000aaaa0000fafaf0f0fafaf0f0ffffffffffffffffffffffffff00ff00ffffffffff00ff00aaaa8888aaaa88888888888888888888ffffffffccccccccffffffffccccccccfafa0000f0f00000fafa0000f0f00000
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0a00000f0a00000fa00fa00fa00fa00fa00fa00fa00fa00ffff00ffffff00ffffff00ffffff00ffff0a0000ff0a0000ff0a0000ff0a0000aaaa8800aaaa8800aaaa8800aaaa880000ff00ff00ff00ffff00ff00ff00ff000055005500550055fffffffffffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 10 => 0xfffafffafffafffaf0f0f0f0f0f0f0f0fffafafafffafafa0000000000000000330033003300330033003300330033000f0f0f0f0f0f0f0f0000000000000000ffaa0000ffff0000ffaa0000ffff0000fffafffafffafffaff00ff00ff00ff00fffafffafffafffafffafffafffafffaffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 1, 11 => 0xfffa0000fffa0000fff00000fff00000ccaaccaaccaaccaaccaaccaaccaaccaaff00aa00ff00aa00ff00aa00ff00aa00fafaaaaafafaaaaafafaaaaafafaaaaacccccccccccccccccccc0000cccc0000ffffffffffaaffaa0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffffffaa0000ffaa0000
  | 1, 12 => 0xfafaf0f0fafaf0f0fafaf0f0000000000505ffff0505ffff0505ffff0505fffffaaaf000faaaf000faaaf000faaaf000fffa0000fffa0000ffaa0000ffaa0000ffaaaaaaff000000ffaaaaaaff0000000f0f0f0f0f0f0f0fffffffffffffffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 13 => 0xccc8ccc0ccc8ccc0ccc8ccc0ccc8ccc0ffffffffffffffffccccccccccccccccfafaf0f0f0f0f0f00000000000000000fafaf0f0fafaf0f0f8f8f0f0f8f8f0f0ffffff00ffffff000000000000000000aaaaaaaa55555555aaaaaaaa55555555eeaa0000eeaa0000eeaa0000eeaa0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 1, 14 => 0xfffaf0f0f0f0f0f0fffaf0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0ccccc0c0ccccc0c0cccc0000cccc0000fafaf0f0fafaf0f0faaaf000faaaf000ffee0000ffee0000ffee0000ffee0000fcf8f0f0fcf8f0f0fcf8f0f0fcf8f0f0fafaf0f0fafaf0f0faf0f0f0faf0f0f0
  | 1, 15 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fff00000fff00000fff00000fff000000000ffffffff00000000ffffffff0000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffffffffffff0000000000000000000000000f0f00000f0fffffffffffffffff05050f0f05050f0f5555ffff5555fffffffafff0fffafff00000000000000000
  | 2, 0 => 0xffffffff00ff00ffffffffff0050f0f00050f0f00050f0f00050f0f0cccc3333cccc3333cccc3333cccc3333ffaa0000ffaa0000ffaa0000ff0000000005000500050005ffffffffffffffffffffffff00000000ff00000000000000fffff0f000000000ffff000000000000fffafffaffaaffaa0000000000000000
  | 2, 1 => 0xffaa0000ffaa0000ffaa000000000000ffffffffcc00cc00ffffffffcc00cc00cc00cc0000000000cc00cc0000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00cccccccccccccccccc880000cc880000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00ffaaffaaff00ff00aaaaaaaa00000000
  | 2, 2 => 0xf0a00000f0a00000f0a00000f0a00000f0f0f0f0f000f0000000000000000000ffffffffcccccccc0000000000000000cccccccccccccccccc88cc88cc88cc88fafa0000fafa0000f0f00000f0f00000eeaacc00eeaacc00eeaacc00eeaacc00fffafffa00000000fff0fff000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 2, 3 => 0x5050f0f05050f0ffffffffffffffffffafaf0f0fafaf0f0fffff0f0fffff0f000050f0f00050f0f00050f0f00050f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fafaf0f0fafaf0f0fafafafafafafafaffeeccccffeecccccccccccccccccccc
  | 2, 4 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaf0f0fffaf0f0fffaf0f0fffaf0f0f00ff33ff00ff33ff33ff33ff33ff33fffefafefa00000000fefafefa00000000ffffcc00ffffcc00cc00cc00cc00cc00fffffffffafaf0f0fffffffffafaf0f0ffaaaaaaffaaaaaa0000000000000000ffaaffaaffaaffaaff00ff00ff00ff00
  | 2, 5 => 0xfafaf0f0fafaf0f0fafa0000fafa00000000ff000000ff000000ff000000ff0005050f0f05050f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ffffffffff5555ffff5555ffff5555ffff5555fffff0f0f0f0f0f0f0f0f000f000f000f000fffaf0f0fffaf0f0fff0f0f0fff0f0f0ffaaffaaff88ff88ffaaffaaff88ff88
  | 2, 6 => 0xffaaffaaffaaffaaffaaffaaaaaaaaaacccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fffafffaff00ff00fffafffaff00ff00ffaa0000ffaa0000ff880000ff8800000000000000ff00ffffffffffffffffff
  | 2, 7 => 0xff00ff00ff00ff0000ff00ff00ff00ff33223322332233223322332233223322fafaf0f0fafaf0f0fafaf0f0aaaa0000fffa0000ffaa0000fffa0000ffaa00000055005500ff00ff00ff00ff00ff00ffff00f000ff00f000ff000000ff00000005050505050505050505050505050505ff00ff00ff00ff00cc00cc0000000000
  | 2, 8 => 0xcc55cc55cc55cc55cc55cc55cc55cc55aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccc33333333cccccccc333333333333333333333333cccccccccccccccc99999999999999999999999999999999aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafafafac8c8c8c8fafafafac8c8c8c8ff00fa00ff00fa00ff00fa00ff00fa00
  | 2, 9 => 0xfffafffaff00ff00ff00ff00ff00ff0033cc33cc33cc33cc33cc33cc33cc33cc33aa33aa33aa33aa33aa33aa33aa33aa0055005500ff00ff0055005500ff00ffffea0000ffea0000ffea0000ffea0000005500ff005500ff005500ff005500ff00ffff0000ffff0000ffff0000ffff00ffffffff00000000ffaa000000000000
  | 2, 10 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffeeccccffeeccccffeeccccffeecccccc880000cc880000cc880000cc880000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffaf0f0fafaf0f0fffaf0f0fafaf0f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0fafaf0f0fafaf0f0eaeac0c0eaeac0c0aaaaaaaa00000000aa00aa0000000000
  | 2, 11 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffffffffffafaf0f0fafaf0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cc88cc88cc88cc88cc00cc00cc00cc00fafaf0f0eaeac0c0fafaf0f0eaeac0c0cccccc88cccccc88cccccc88cccccc880055ffff0055ffff00ffffff00ffffff33773377337733773377337733773377
  | 2, 12 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffcc00cc00cc00cc00cc00cc00fffaf0f0fffaf0f0f0f0f0f0f0f0f0f0ffaaff00ff00ff00ffaaff00ff00ff00ffffffff0000000000000000ffffffffffffffffffaa0000ffffffffffaa0000ffaa000000000000ffaa000000000000fefefefe00000000fefefefe00000000
  | 2, 13 => 0xffaaffaaffaaffaaffaaffaa00000000cccccccccc88cc88cccccccccc88cc88f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0fffaf0f0fffaf0f0fafaf0f0fafaf0f000ff00ffff00ff0000ff00ffff00ff00ff00ff00ff00ff00aa00aa00aa00aa00ff0000ffff0000ffff0000ffff0000ffcc88cc88cc00cc00cc88cc88cc00cc00
  | 2, 14 => 0xffff0000ffffffff0000ffff0000aaaa000000000000aaaa000000000000ffffffff00000000ffaaffaa0000000000ff00ff00ff00fffffffffffffffffffffaff00fffaff00fffaff00fffaff00fafaf0f0fafaf0f0fa00f000fa00f000ffffccccffffccccffffccccffffccccffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 15 => 0xaaaaffff00000000aaaaffff00000000cc00cc00cc00cc00cc00cc0000000000aaaa5555aaaa5555aaaa5555aaaa5555fffff0f0fffff0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0aaaa000000000000eeaaeeaacc00cc00cc00cc00cc00cc0005050f0f0f0f0f0f05050f0f0f0f0f0ffffa0000fff00000fffa0000fff00000
  | 3, 0 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccccccccccccccccc00cccccc00fafafffffafafffffafafffffafaffff00ff000000ff000000ff000000ff0000aaaaffffaaaaffffaaaaffffaaaaffffffaaffaaffaaffaaffaaffaaff00ff0000aa00aa00aa00aa00aa00aa00aa00aaf0f0f0f0f0f0f0f0fff0fff0fff0fff0
  | 3, 1 => 0xaaaaaaaaaaaaaaaa8888888888888888afaaafaaafaaafaaafaaafaaafaaafaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee000f0f0f000f0f0f000f0f0f000f0f0fffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc000000000000fffffffffafafafafffffffffafafafa0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 3, 2 => 0xffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafaffffffffffffccccccccccccccccccccf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5aaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa0000000000000000333333333333333333ff33ff33ff33ff55550000ffff000055550000ffff0000
  | 3, 3 => 0xfff0fff000000000fff0fff000000000fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafafff55ff55ff55ff55ff55ff55ff55ff55faaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffffffffffffaaaaaaaaffffffffaaaaaaaa
  | 3, 4 => 0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffafafafffafafafffafafafffafafaaaaaaaaaffaaffaaaaaaaaaaffaaffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888
  | 3, 5 => 0xff55ff5500000000ff55ff5500000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaafafafafafafafafafafafafa00000000ffffffffffffffffcccccccc00000000ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccccc000000cc000000
  | 3, 6 => 0x333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa55555555ffffffff55555555fffffffff0f0f0f0c000c000f0f0f0f0c000c000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaaaaaaaaaffffffffaaaaaaaaffffffffff00cc00ff00cc00ff000000ff000000
  | 3, 7 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222faaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff000000ff00ff00ff000000ffaaffaaffaaffaaffa0ffa0ffa0ffa0fefefefefefefefefefefefefefefefeeeaaeeaa00000000eeaaeeaa00000000
  | 3, 8 => 0xff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafafaaaaafafaaaaa0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000550055005500550055005500550055fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 3, 9 => 0xff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00cccccccccccccccccccc8888cccc888888aa88aa88aa88aa88aa88aa88aa88aafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0c000c000c000c000c000c000c000c000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 3, 10 => 0xff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f0000000000000000005050505050505050000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffaaaaffffaaaaffffaaaaffffaaaafafafafaf0f0f0f0aaaaaaaa00000000ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000
  | 3, 11 => 0xfafafaf0fafafaf0fafafaf0fafafaf005050505ffffffff05050505fffffffffffffafafffffafa000000000000000033333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00fffafafafa00000000aaaaaaaa000000000505050505050505ffffffffffffffffff0aff0aff0aff0aff0aff0aff0aff0a
  | 3, 12 => 0x55555555ffffffff0000000000000000ffaaffaaaaaaaaaaff00ff0000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000fafafafafafafafafafaf0f0fafaf0f00000ffff00ffffff0000ffff00ffffff
  | 3, 13 => 0xf0f00000f0f00000f0f00000f0f0f5f5f5f5f5f5f5f50000000000000000cc00c000cc00c000cc00c000cc00c000f0faf0faf0faf0faf0faf0faf0faf0faeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffaaffaaffffffffffaaffaaffffffff88008800880088008800880088008800ffffffffcc00cc000000000000000000
  | 3, 14 => 0xffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc000000000000000000aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccf0f0f0f0f0f0f0f0a0a0a0a000000000c0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 15 => 0xffff0000ff000000ffff0000ff0055554444555544445555444455554444ffff0000ffff0000ff00000000000000aaaaaaaaffffffffffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000ffaaffaaffaaffaaffffffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 4, 0 => 0x55550000000000005555000000000000ffaaff88ffaaff88ffaaff88ffaaff880a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a55555555555555550000000000000000cfcfcfcfcfcfcfcfcccccccccccccccc00050005000500050005000500050005050505050f0f0f0f050505050f0f0f0ffffafffafafafafafffafffafafafafa
  | 4, 1 => 0xccccccccccccccccccc0ccc0ccc0ccc005050505555555550505050555555555aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030
  | 4, 2 => 0xaaaa0000aaaa00008888000088880000ccccccc0ccccccc0ccccccc0ccccccc0fafafafafafafafaffffffffffffffffffaaffaaeeaaeeaaffaaffaaeeaaeeaa1111111111111111111111111111111155555555505050505555555550505050fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0faaafaaafaaafaaa0000000000000000
  | 4, 3 => 0xffaaffaaffaaffaaff88ff88ff88ff88ccccccccccccccccccccccccc0c0c0c0fffafffafffafffafafafafafafafafafafaaaaafafaaaaaf0f00000f0f00000f0f0f0f0f0f0f0f0c000c000c000c000ccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff
  | 4, 4 => 0xffffffff0000ffffffffffffffffffff333333333333333333333333faaafaaafaaafaaaf000f000f000f00000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030fffafffafffafffaffaaffaaffaaffaa
  | 4, 5 => 0xafaf0f0fafaf0f0fafaf0f0fafaf0f0feaeaeaeaeaeaeaeac0c0c0c0c0c0c0c011551155115511551155115511551155555555555555555555005500550055005555000055550000000000000000000055555555550055005555555555005500fafa0000fafa00000000000000000000aaaaffffffffffffaaaaffffffffffff
  | 4, 6 => 0xccccc000ccccc000ccccc000ccccc00000550055005500555555555555555555fefafefafefafefafefafefafefafefa0000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaff55ff55ff55ff550000000000000000ffaafaaaffaafaaaffaafaaaffaafaaaaaaa0000aaaa0000aa000000aa000000
  | 4, 7 => 0xfa00fa00fa00fa00fa00fa00fa00fafffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f0babababababababababababababababa03030303030303030303030303030303ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff
  | 4, 8 => 0xff000000ff00ff00ff000000ff00ff00fafafafafafafafafafa0000fafa0000aaaaffffaaaaffff0000000000000000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f000003333333333ff33ff3333333333ff33ffff00ff00aa00aa00ff00ff00aa00aa00
  | 4, 9 => 0xaaaaaaaa00000000ffffffffffffffff05050505050505050f0f0f0f0f0f0f0fccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaafffffafffafff0fff0fffafffafff0fff000550055ffffffff00550055ffffffffffccffcccccccccccccccccccccccccccc000000cc000000cc000000cc000000
  | 4, 10 => 0x55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0eeaaeeaacc00cc00eeaaeeaacc00cc00eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 4, 11 => 0xccccccccccffccffccccccccccffccffffffa0a0ffffa0a0ffffa0a0ffffa0a000000000000000005555555555555555fafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff000005555ffff5555ffff0000000000000000ffffffffffffffffcccc0000cccc0000
  | 4, 12 => 0xffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000aaaaa0a0aaaaa0a00000000000000000
  | 4, 13 => 0x55555555000000005555555500000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaa0000aaaa0000aaaa0000000000005555000055550000555500005555000000003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeefffffff000000000fffffff000000000
  | 4, 14 => 0xcccccccccccccccccccccccc888888880f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00aa00aa0000000000aa00aa00000000aaaa00aaaaaa00aaaaaa00aaaaaa00aaccccffffccccccccccccffffcccccccc3333333333333333ffffffffffffffff00555555005555550055555500555555fafafafafffffffffafafafaffffffff
  | 4, 15 => 0xf5f5f5f5f5f5f5f55555555555555555aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecccccccccc00cc00cc00cc00cc00cc0000aa00aa00aa00aa00000000000000000000ffff0000ffff3333ffff3333ffff
  | 5, 0 => 0xff55ff55ff55ff55ff00ff00ff00ff00ffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000cc00cc00cc00cc00ccccccccccccccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccffccffccccccccccffccffcccccccc
  | 5, 1 => 0xff000000ff0000000000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffff0055ffff0055ffff0055ffff005500000000000000003333333333333333aaaaaaaa22222222aaaaaaaa22222222ff00ffffff00ffffff00ffffff00ffffff33ff33ff33ff33ff33ff33ff33ff33fafafafafafafafafa00fa00fa00fa00
  | 5, 2 => 0xffaaffaaffaaffaaffaaff00ffaaff00f0f0f0f0f0f0f0f0a0a00000a0a00000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00ccccff00ff00cc00cc00cc00cc00cc00cc00ffffffaaffffffaaffffffaaffffffaaffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00
  | 5, 3 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaacccccccccccccc00cccccccccccccc00aaaa0000aaaa0000ffffffffffffffff55555555555555554444444444444444fafaf8f8fafaf8f8fafaf8f8fafaf8f8ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000
  | 5, 4 => 0xcc00cc00cccccccccc00cc00ccccccccaaaa0000aa000000aaaa0000aa000000ffffcc00ffffcc000000000000000000ffffffffffffffff0000ffff0000ffffcccc0000cccccccccccc0000ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 5, 5 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff0000000000000000ffff0000ffff0000fffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaaaaaaa000000008888888800000000
  | 5, 6 => 0xfffafffaffaaffaafffafffaffaaffaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 5, 7 => 0xaaaaa0a000000000aaaaa0a0000000000505000005050000050500000505000055555555555500005555555555550000f5f5f5f500000000f5f5f5f5000000000a0a00000a0a00000a0a00000a0a0000ccfcccfcccfcccfcccfcccfcccfcccfcaaaaaaaa88008800aaaaaaaa88008800ffaaffaa000000000000000000000000
  | 5, 8 => 0xfffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff0000000000ff00ffffffffffcc00cc00ffffffff0000000033333333333333333333000033330000ffff0000ffff0000cc000000cc000000ffff00f0ffff00f0ffff00f0ffff00f0ffffffff00000000ffffaaaa000000000000ffff0000ffffffffffffffffffff
  | 5, 9 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffaaaa0000ffffffffaaaa0000ffffffffff00ff00ff00ff00ffffffffffffffffffaaffaaffaaffaaffaaaaaaffaaaaaafff0f0f0f0f0f0f0fff0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0
  | 5, 10 => 0xffffffffffffffffff00ff000000000000003333000033333333333333333333ff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaa2222aaaa2222aaaa2222aaaa2222ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 5, 11 => 0xcccccc00cc00cc00cccccc00cc00cc00ffff0000ffff0000ffffffffffffffffffaaffaaffaaffaafaaafaaafaaafaaaccc0ccc0ccc0ccc0cc00cc00cc00cc00cccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33
  | 5, 12 => 0xeeaaeeaaeeaaeeaacc00cc00cc00cc00f0f0f0f0f0f0f0f03030303030303030cc00cc00cc00cc00cc000000cc000000ccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa0000aaaaaaaa00aa00aaaaaaaaaa00aa00aa5555555555555555ffffffffffffffff
  | 5, 13 => 0xffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffcc80cc80cc80cc80cc80cc80cc80cc80ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000
  | 5, 14 => 0xf0f0f0f0f000f000f0f0f0f0f000f003333ffff3333ffff3333ffff3333fffff0f0f0f0fffff0f0f0f0f0f0fffff0f0ccffccccccffccccccffccccccffccccfafafafaf0f0f0f00000000000000000fffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3eeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
  | 5, 15 => 0xfafafafaf8f8f8f8fafafafaf8f8f8f8ffffccccffffccccffff0000ffff0000cccccc00cccccc00cccc0000cccc0000ffaaff0000000000ffaaff0000000000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa0000
  | 6, 0 => 0xffff0000ffff0000eeee0000eeee0000aaaaffff0000ffffaaaaffff0000ffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555ffff0000ff000000ff000000ff00000005050505000000000505050500000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333
  | 6, 1 => 0xaa000000aa000000aa000000aa0000ff550000ff550000ff550000ff5500005555ffff000000005555ffff00000000005500550055005500ff00ff00ff00ffff88ff88ff88ff88ff88ff88ff88ff88ff00c000ff00c000ff00c000ff00c000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000ffffffffffff
  | 6, 2 => 0x55000000550000005500000055000000000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff0000000000550055005500550000000000000000fafafafa00000000f0f0f0f000000000eaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 6, 3 => 0xffaaffaaffaaff00ffaaffaaffaaff00aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 6, 4 => 0xfffaffaafffaffaafffaffaafffaffaaffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c0aaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f0000000000a0a0a0a0a0a0a0a0000000000000000
  | 6, 5 => 0xccccccccccccccccccccccccffffffffffffffffffaaffaaffaaffaabbaabbaabbaabbaabbaabbaabbaabbaafffafffafffafffafff0fff0fff0fff0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0fafafafafafafafac8c8c8c8c8c8c8c8ccccccccccc0ccc0ccccccccccc0ccc0cccccccccfcfcfcfcccccccccfcfcfcf
  | 6, 6 => 0x55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cceecceecceecceecceecceecceecceeffaaffa0ffaaffa0ffaaffa0ffaaffa0aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 6, 7 => 0x555555550000000055555555cccccc00cccccc00cc00cc00cc00cc00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffff00000000eeeeeeee00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00cc000000cc000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c022aa22aa22aa22aa22aa22aa22aa22aa
  | 6, 8 => 0xfafafafafafafafafafafafaf0f0f0f0ffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff000000000000000000000aaaa0000aaaa0000aaaa0000aaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff
  | 6, 9 => 0xeaeaeaeaeaeaeaea0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0fafafafafa00fa00fafafafafa00fa0000000f0fffffffff00000f0fffffffffffffffff00000000ffffcccc00000000005500550000000000550055000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffff
  | 6, 10 => 0xffff3333ffff33333333333333333333000f000f000f000f000f000f000f000fffffffffff000000ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000
  | 6, 11 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33fafafafafafafafafaf0faf0faf0faf005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffeaeaeaea00000000eaeaeaea000000000a0a0a0a000000000a0a0a0a00000000
  | 6, 12 => 0xcccccccc00000000ccccccccffffffffaaaa0000ffffffffaaaa0000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaa0a0a0a0aaaaaaaa00000000ffffffff00000000fcfcfcfc00000000ffccffccffccffccccccccccccccccccaaaaaaaaffffffff00000000ffffffff
  | 6, 13 => 0x55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00550055555555550055005555555555ff55ff00ff55ff00ff55ff00ff55ff00ffccccccffcccccccccccccccccccccc05055555050555550505555505055555aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff
  | 6, 14 => 0xff55ff55ff00ff00ff55ff55ff00ff00ff05ff05ff05ff05ff05ff05ff05ff05333333333f3f3f3f333333333f3f3f3fffffffffffccffcc0000000000000000cc00cc00c000c000cc00cc00c000c000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff15151515151515151515151515151515ffffffff00000f0fffffffff00000f0f
  | 6, 15 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa0000ffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000fafaaaaa00000000fafaaaaa00000000ffff0000ffff0000ffcc0000ffcc0000
  | 7, 0 => 0xeeeecccceeeecccceeeecccceeeeccccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f000f000f000f000f0ffffffffffffff000000000000000000fff0fff0fff0fff000000000000000000000cccc0000ccccccccccccccccccccfafac8c8fafac8c8fafac8c8fafac8c855555555444444445555555544444444
  | 7, 1 => 0x5555000055550000ffff0000ffff0000ff00ff00ff00ff00ff00ff00aa00aa00ffaaffaaffa0ffa0ffaaffaaffa0ffa033333f3f33333f3f33333f3f33333f3fccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00ccffaaaaaa00000000ffaaaaaa00000000
  | 7, 2 => 0xdd55dd55dd55dd55dd55dd55dd55dd55ffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000fafafafafaf0faf0fafafafafaf0faf0f5f50000f5f50000f5f50000f5f5000000000000000000000f0f0f0f0f0f0f0f
  | 7, 3 => 0xccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 7, 4 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffff0000ffff0000f0f00000f0f00000eaea0000eaea0000eaea0000eaea00000000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccaaaaaaaa88888888888888888888888800000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 7, 5 => 0x333333ff333333ff333333ff333333ffffffaaaaffffaaaa0000000000000000fafa000000000000fafa0000000000000000ffffffffffff0000ffffffffffffffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff
  | 7, 6 => 0xffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333fff0fff0ff00ff00fff0fff0ff00ff00ffaaffaaffaaffaaffaa0000ffaa0000
  | 7, 7 => 0xff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330ffffffff00000000ffffffff33333333ffaaffaaffaaaaaaffaaffaaffaaaaaafafaf0f0aaaa0000fafaf0f0aaaa0000ffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ff00ff00ff00ff00f000f000f000f000
  | 7, 8 => 0xfafafafafafaf0f0fafafafafafaf0f0faaa0000faaa0000faaa0000faaa0000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc
  | 7, 9 => 0xffffffffffffffff333333333333333333333333333333330000000000000000ffffffff00000000cccc00000000000033333333ffffffff33333333ffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffcccccccccccccccccccccccccccccccfcccfcccfcccfcccfcccfcccfcccffafafafafafafafaf8f8f8f8f8f8f8f8
  | 7, 10 => 0xff00ff0000000000ff00ff00fafafafa000000000000000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaaffaaffaacc88cc88ffaaffaacc88cc88fafa0000aaaa0000fafa0000aaaa0000faaafaaa00000000faaafaaa00000000fafafafaaaaaaaaaf0f0f0f0000000000000000000000000fffff0f0fffff0f0
  | 7, 11 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0fffffffffffffffffafafafafafafafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00aaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff
  | 7, 12 => 0xfeaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff555555555555555555550000555500005555550055555500555555005555550000000000fffff0f000000000fffff0f0
  | 7, 13 => 0xffffaa00ffffaa00ffffaa00ffffaa0000ff00ff00ff00ff33ff33ff33ff33fff5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0fffffcfcfffffcfc00000000000000005555555500000000ffffffff00000000ccc0ccc0cc00cc00ccc0ccc0cc00cc000000ffff0000ffff0000000000000000ffeaffeaffeaffeaffeaffeaffeaffea
  | 7, 14 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee00000000eecceecceecceecceecceecceecceeccffffffffffffffffaaaaaaaa00000000fcfcfcfcfcfcfcfcccccccccccccccccffffffffaaaaaaaa0000000000000000cccc000000000000cccc000000000000
  | 7, 15 => 0xffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeeccccccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 8, 0 => 0xffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa44444444444444444444444444444444ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000
  | 8, 1 => 0xffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00
  | 8, 2 => 0xffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff0f0f0f0ffffffff00000000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 8, 3 => 0xeeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ffffffffaaaaaaaaffffffff00000000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 8, 4 => 0xffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000cccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000
  | 8, 5 => 0xffffffffffffff00ffffffffffffff0055005500550055005500550055005500cccccccccccc0000cccccccccccc0000ffffaaaaffffaaaaffff0000ffff0000fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffffffffaaaaaaaa
  | 8, 6 => 0xffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 8, 7 => 0xffffeeeeffffeeeeffffeeeeffffeeeeececececececececececececececececfffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000
  | 8, 8 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000
  | 8, 9 => 0xffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000cccccccc000000000000000000000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcfcfcfcfc0000000000000000ffff0000f0f00000ffff0000f0f00000
  | 8, 10 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffa0a0a0a0ffffffffa0a0a0a0eeeeeeeeeeeeeeeecccccccccccccccccccccccc88888888cccccccc88888888fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc
  | 8, 11 => 0xcccc0000cccc00000000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6014008044006008008004
  | 5, 0, 0 => 0x608005810008a00c0a00e03c01940180c03e07803280300403800806501807407010034a0500e00e02006940181b01c0400d281903005c08006501805805810008a00c0280702a01940a01301c04009280302202c0800f50060380080d00ca00c0600b01401140180500e02403280301001c008065
  | 5, 0, 1 => 0x60140802d058a00c0a01802001140180505604003280305400800806500601400806052a00c0601004801140180c01608802280c0160a01380650060980700100ca0580a00b01401940180504a0040328030280401200450060140380100ca00c0880b02008d401814016088022803042014008065
  | 5, 0, 2 => 0x1807007010062a00c060010600a540183901c00403280300a0041c006501802c1b83600ca00c0c0170200c940182f01c0d403280300a01c1a00650060381981e00ca064058170200c940180c01c00418a80301806008004500606c08030058a00c1780e00201940180505c00403280c02c02c050065
  | 5, 0, 3 => 0x605005842008a0300980702004940180c01604000280301604020804500601408030052a0f40180500e00540180503e00403280c07801c08030502c0500c01000ca00c0a00b00201140180b02e10019280307e01c1f006507a00c0100e002a0301e00e0200ed40180200201816280c074038080305
  | 5, 0, 4 => 0x1802c2484800ca00c060010760b140180508e00419280300a11808006501802c08044008a00c0580502001140180c01610802280301801c0f006501807003810034a00c0581b0200114018050021140328140160402200450060140704300ca0300b01802001940180c01600402280300a01c0801a5
  | 5, 0, 5 => 0x602c08052008a0302880e02004940181401602802280301802c0800450a000c0a00b020a0080700108801940180500e13403280c0160dc27806500600805810000a00c0a00b02001140604e01604019280300403826806501813007001034a00c1780e02006940180700212c032803004004250065
  | 5, 0, 6 => 0x1400180c01604140182001604019281602802c0800450a604c07010024a0501e00e0200c140181401c0040d280500e004220065
  | 6, 0, 0 => 0xc3086002016807b000006014070010be01980000c0780380805e060c0000180c01c1742d006600000c0580e0441480330000060300581005a0b180000301802c08032052c0000180c00e17012006600016c0980e0201680930000060300582b0200198000590b002c1281000cc0001e80302802c07010600015c1e85601802c08300001802c1281008801980000300a0380805500cc0002a00c09c02c080066
  | 6, 0, 1 => 0xc0a00b0841280330000060300f05a01e0b18000030280600701000cc0000186b00a0380a80660000300580e0b41a80330000060500580e0d201980000c07811c07010060c0000180e0200902900660000302700b01c0880330000060500580e09a01980000304c02c0701000cc000018210161a008006600000c0600b02019c1630000060300586609001980000c0161943206300cc0002d80b01c1882d0126
  | 6, 0, 2 => 0x302607501c04003300000602c0281000c0a58000030280383a01000cc0000180c01604039806600000c2a00c016040393000018130058710200198000030181c008006058c0000180c016040378326000050058100941100330000060300280700201980000301802c1700100cc0000600b07801c0800660000302700e0200900330000dc0500580e02004980000301808405810008c0000604e0da1b0080066
  | 6, 0, 3 => 0xc058170201f803300007a00c0600b02011580000c0260380805e024c0000180c0fa0380081a600000c0a00e0201f00330000061ac0701009601980000301802c23822064c0000187b01603808006600000c0600b0200183d30000061ac0281009401980000c0261e40805a024c0001e8030181c00701060000300581008801814b0000060300580e0f001980000300a1dc0701000cc0000187601607c0800f6
  | 6, 0, 4 => 0xc2d80b10a0400330000060303686c0201c980000c02611c07010024c0000181401601c0800660000304200e0201680330000060300700106020d80000301811c08024064c0000603c01c1681103060000303e83c01c040183000006030058101040a580000301820407010076c0000182a00402c08006600000c0600b01c08839300001802c070101000198000030420500581000cc000018140160383f8066
  | 6, 0, 5 => 0x640600b11c04003300011a0300980e02016980000301802c0708c00cc000000030040380080650000302700b0200181630000060300581011601980000300a01c4501000cc0000a00b01c0042200660001b80607001c0400930000b602c4480e02001980000301802c0808810ec0000180b03604025006600000c0a00b01c17003300000602c0805200c0b1800003018038080240e4c0000180b10c0402d00f6
  | 6, 0, 6 => 0x300980e0c41680930000062540580e0200198000030d60140700100cc0001e80c09c02c07010600000c0600b01c0404a30000b602c0805a0240b18000030220500581000cc0000180501c00403093600000c0a00b01c100033000006014070010b40c980000c12402c4881000cc0000180c01c0040303b60002400a00b01c0400330000ae0f40181401604180000307e0384785a00cc0001e803016038080526
  | 6, 0, 7 => 0xc4d80b01c0400330000060500580e01201980000301802c0383400cc0000189a01601c080066006160028010b4018163800018070070100bc0698000030162644785a00cc0000187005e038080066000240058100b403c163000032030058470200c980000c02603808012130c0000180b0200e020806600000c0600e12e1680330000062580581702001980000301820403810060c0000182012c02c080066
  | 6, 0, 8 => 0xc4b0050022840330000060301080b0200198000000060140380100ca0000180b05e03808006600000c2a0200160400330000180702380e0200698000030180380f05e00cc0000180b036038008066000030058a002011003300000602c4f80702001980000c13c02c0381000cc0000603c01c04031830600000c0600b13a04019300000602c1f05a1380b180000c0260382d022024c0000607d026038080126
  | 6, 0, 9 => 0x500580e0841100330000060840a00b01401980000301802c0083800cc0000180c08e0380f006600000c0600b01c04018b0000180f00805a0600b180000301802c53810052c0000600e14c1f02d0a5600000c060a401c0040330000060300581014601980000301801c00806060c0000180c0160403902c600000c060a2114040033000006014070341420198000030a802c0b81000cc0000180b00e088208066
  | 6, 0, 10 => 0xc0600b00e13c0330000060300c0470200c9800003016038080ae00cc0000182001c04012006600000c0a00b0e20400330000060803686c0200198000030180385681e00cc000018140160381b006600000c1080b0201480330000060300701015801980000315602c0703e00cc0000182001603811006600000c0a00b15404003300000601c0802408201980000307e0381f0a900cc0000180b01c168540066
  | 6, 0, 11 => 0xc5880501c040033000006030058aa02019d80000c0262240701000cc0000601c01c0400d0b060000300e00e0b40880d300001804c070100c604980000c0fa07007010034c0000180c00e00412006600000c0580e02016857b0000d60140701008801980000302802c0701500cc0000180201c04000806600000c0a07501c0400330000ae00c0600b02020d8000030040380086300cc0000180c02202c080066
  | 6, 0, 12 => 0x300700117416818300001804c0805a0240b18000030180fc0381000cc000018020160381100660000840b0140160400330000060303e80e03c0198000030280381102400cc000018140160385c80660000300588901c1880330000182e00581000c0b180000c016264138b700cc000018b600a01c08006600000c0a00b01c2d40330000182d00e00e02006980000313402c5981000cc0000600b112038590066
  | 6, 0, 13 => 0xc028070200040330000060500580e17e01980000301607c0804100cc0000180c04202c05006600000c058050200e00330000060140381000c0c180000301802c0f8bf00cc0000601301c0405f01260000305e896016040033000006050058100940198000030040380802400cc0000581b01c04022006600000c0607501c04033b0000060140386c0200198000030182f00380100cc0000180b176038080066
  | 6, 0, 14 => 0xc0580e02031c03300000627c0805a0600b180000318c02c080c500cc0000601c01c0403181a600000c0580500e08803300018800c0600b0200198000c30060140381000cc0000180c01c07861006600000c1000b0200181630000060fc0703e14201980000301802c08006052c0001e80301601c0804160000301e00e0fe1681830001820300580704e0198000030a802c6001000cc0000600b0200e0220066
  | 6, 0, 15 => 0xc0a00b044018163000006014038100480198000030180380f06300cc0004d01c0e20402d006600000c1c80b01c0400330000060300581f00201980000319a02c0381000cc0000180c0e00385c806600000c6600b01c0400330000060140700119601980000301802c23840064c0000180c1940380805a60003240180c01604016300001802c640100b401980000c01601c1104400cc0001e80304002c070106
  | 6, 1, 0 => 0xc0100b0200181630000060303801009401980003d0060500580e044c000018140200900302c600000c060d10160401930000180840b00b02001980000301802c08030052c0000603c01c04050830600000c0600b1a00401630000060500580e00201980000302802c6781000cc0000181419c03808006600000c028011420181630000180700805a0340b180000c00e0401204400cc0001e80301802c038016
  | 6, 1, 1 => 0xc0600b01c0406b3000006030058220ce0b180003d0060300701e0b4c0001e80300402c07010600000c0600b00e3540330000060300582e02001980000302802c080061a8c0001e80302803808024600030c0601c00e0400330000182901e00e02001980000301802c0f810064c0000181802e03808006600034c0580e02011003300007a00c0280e00228580000301834807010060c0000180c03c1680302c6
  | 6, 1, 2 => 0xc0601004819c163000006030700100b40198000031be02c0701000cc0000604e0160385a806600000c0600b01c3780330000063740700114201980000301802c6e010064c000018140160386d80660000302600b01c0406d300000616c0580702001980000302802c070d900cc000018d801603808023600000c3800e020104033000006038198100f801980000302802c07010064c0000180c01635c0802c6
  | 6, 1, 3 => 0x300580e0203a80330000060300580e0860198000030420800581000cc0000180501c3a400806600000c0600b00e0400d300000602c478e80b42958000030160402505200cc0000180c01639c08006600000c2a00b020398033000006030058a002001980000300a3940701000cc000018e40160400302c600000c0581008a1040330000060307180e0020198000e20060500581000cc0007080c0160380805a6
  | 6, 1, 4 => 0xf40180b00a01c0830001c400c0600b02019d80000c01607c0804400cc0000180501c0405081a600000c0a00b01c3b852b0000060503080e02001980000302802c0704200cc0000180b00a07c08006600000c1000b00e0400330000060300581000c3b58000030163b00808f00cc0000180c0e00380080660000300980e0202840930000181380581009401980000300a0402d0eb058c0000180b1b61680782c6
  | 6, 1, 5 => 0xc0600b01c2d43930000061d80701e0b403d8000f501802c1b81000cc0001e80302802c0802c60001380580e0201040330000060840a00b0440198000140160380804400cc0000180b1e81680782c600000c0600b1e60400330000063c80580e08401980000302802c7881000cc0000180b13e3c008006600000c0600b00e3bc0330000060300581008a03d80003d01802c03810088c0000180c016004228066
  | 6, 1, 6 => 0x301e0100b41281830000b002c0805a1f60b180000301802c0804a0e4c0000604e01603800806600000c0a00e0b80900330001f400c0600b08e04180000301802c080f900cc0000180c01601c080f8600000c5200201c00403300000602c070010a40198000031ee0500581000cc0000186b00a03808006600000c028070022840330000060840a0100480198000030c20402d00f058c0000180c0163d8080326
  | 6, 1, 7 => 0x404058100b403c1630000060300580e02040180000301804c0381000cc0000580e14c23c2d0a5600000c0580e0201043930000060300701e1420198000190301a00805a00cc0000604e0163fc08006600000c6300b08e04007b00000602c238100820c980000301606c0701000cc000018fe01601c08006600002c070100b43f40330000180700701014206980000c1f802c4881000cc000018a413e038080066
  | 6, 1, 8 => 0x300581008a1100330000060500580e0200118000030280140700100cc0000180c01601c31006600000c8200b01c04003300000602c0281008a01980000c0380380485a034c0006180c09803800806600000c0600b0200e00330000181380580e1b20198001030060300580e020c0000610201c0402d03060000500583c01c0400330000181c0070100880198000030181c00703500cc0001e00e020168208306
  | 6, 1, 9 => 0xc0280e0024300330000ac0300580e02001980000302802c0710b00cc0000604c01642808006600000c0a00e00242403300001802c0381014c0198000030a802c0b82200cc0000601301c2e42d012600000c0600b11c040193000006030058470020c98000030180380090800cc0000600e02016883830600000c060210160880330000060300584602001980000302802c0810600cc0000180b01c4142d0066
  | 6, 1, 10 => 0x2400580e1b616807b0000184440580e02001980000c07803808110060c0001e80304205005810600000c2a01702009003300001802c1e00e02019d80000300a0042d00f058c0000190f0160380800660000301e00e00216818310e0180140710d0b4019c000030180840802400cc0000180b01c10829006600000c0600b00e0880330000060300580e0021c980000302802c070101b4c0001e8030f602c070106
  | 6, 1, 11 => 0xc6980b01c0400330000180700805a03445980000301802c1282200cc0000180c01c1f02d11560000300e0710201680d30000060500580e2280198000030a802c8981000cc0000180c0160a008006600000c0280e2240040330000060800580e16a01980000b01c0402904400cc0000180c0163fc08072600000c060070200900330000181380580e08401980000c0260402d04a024c0000180c1ee02c080066
  | 6, 1, 12 => 0x1500c80b02e04003300000602c4785a05829580000301802c07010234c0000600b1120381b00660000f40180c0164640830000060500580e2300198000900c20380805a01ec0000182001604025006600000c0602502009003300000614c0580e02001980000c0e00f00701000cc0000600e0202e82d030600000c108140300400330000260380805a08204980000301802c070d90e4c0000182101645c080066
  | 6, 1, 13 => 0x300584702011019300023e00c0600b02001980000302802c1104a00cc0000180c0160401d82c600000c0580508e040193000006050058100b401180000323c0300581000cc0000180c0160382107260000640600b00e04003300001804c070010b404980000302820407010060c000018140160408e806600000c0591c0201680330000060500704221201980011b0160380805a00cc0000180c016038080046
  | 6, 1, 14 => 0xc0600b04401814b0000060300f05a09401980003d00615005817020c0000180201604025006600000c0a01009409003300007a00c0602101604180000c016038080440e4c0000180e00228425806600000c058070021040330000060305200100c0b180000301802c08121058c0000180500228425006600000c0a00b01c0d00330000060309000e02006980000c0380402d04a034c0000600b13209c318066
  | 6, 1, 15 => 0xc0a00b01c0400330000ae1580600b02001980000324c0500581000cc0000180c12c02c080d6600000c1000b01c0040330000060500700100c0c18000030180382d12500cc0000600b24803800806600000c100ce01c0400330000380380805a08206980000300a0389185a00cc0001e80301802c0381060000640600b04a04003300007a00c060a401c0058000030160402910600cc0009100c0160dc080066
  | 6, 2, 0 => 0x300e00e0021680d30000060300c00702001980003d00603005825020c0000185403005c08006600030c0181401c0040330000060140700125601980000302802c9501000cc0000180c01601c26806600000c9480b0360400330000060301081802001980000302802c08006008c0000180c25003800806600000c0701e0b41040330000060500586002001980000301804012006052c0000181401649c320066
  | 6, 2, 1 => 0xc0600b0201680230000181300580e02006980000300402c0700100cc0000180c0160408e806600000c0a00e00209003300000602c0381009601980004e02802c0701000cc0000180b00e0409700660003d40a00b1220400330000060300581025a01980000c01c0402d12c024c0000180501c28426806600000c0a00b2140400330000060800580e1b201980006e01802c03810024c000018cd00e040120066
  | 6, 2, 2 => 0xc0600e03c01849b000006030058070fe01980003d00605005810094c0000182001603821006600000c060070201f00330000061d80580702003d8000031780500700100cc000058070201042200660000301f80e14c1680330000060501f80e02001980000300a0380800605ac0000609e01603808006600000c9880b01c0400330002600300e00e02016980000301802c950100cec0000180c0164bc080066
  | 6, 2, 3 => 0xc0580500e0040330000060384781e0b401980000301802c08006008c0000600b1322982d006600000c0600b00e170033000006050058990200198000c102802c0702700cc0000600b09201c08006600000c0600b26616803300007a00c0600b0200a58000200160380804400cc0000600b01c2982d09c600000c4b06b00a040033000006030070de04801980000301802c0804500cc0000180c264038008066
  | 6, 2, 4 => 0x15c0181401604003300002802c070220880198000030160380805200cc000018140160040302c600000c0581008219c1630000182400580702001980000c01c0409c05a024c0000613702603808012600000c2a00b02e1000330000060300580e0b44d98000c407a00c0600b020c0000600e0201689a81a60000309a00e0201680930000060500580e0201c980000c01601c0084400cc00001814016038050066
  | 6, 2, 5 => 0xc0d80e0200181830000180380f05a0880198000020160380804400cc000018140160389f00660000500701004811003300007a00c0a00b01c00580000301802c9e81000cc0000193c01603808006600000c0600e0204ec0330000181380580e0200198000032740402d00f058c0000280e00228422006600000c0600b0204e41930000060500581001e0b180000301802c0384000cc0000181401c108120066
  | 6, 2, 6 => 0x30c0601d01c04003300003202c340100b40c980000c0780380803010ec0006181403803808006600030c0181b01c0400330000180700701028406980001602802c0701000cc0000180501c0d086006600000c0600b00219c1630000060300580701201980000318c02c0806f01ec0000600b28203813806600000c060140160400230000061ac0280e04401980000328005c0701000cc0000180c01c0402d13f6
  | 6, 2, 7 => 0xc0600b01c0403930000160140381008801980000c0162441b14600cc0000181b01c0401200660000300580e28a168033000006030058470200c980001900a0380085a00cc0001e09f01c0402d030600000c0281701c00403300012002c300100b403d80000301606c0702200cc0000180501c02450806600000c0600b01c5102d30000060300580e286019800003010038008a100cc000018140160386a8066
  | 6, 2, 8 => 0xca580b01c0400330000180f0950100b40c180000300a0380814a00cc0001e80302802c07042600000c0280701c0040330000060300803804801980001401604022006058c0000180e020168a4806600000c0a00b01c0400d30000285200580e02001980000301802c0383600cc0000603c01c0402d030600000c0600b01c51c0330000060500584200c0b180000301802c1103800cc000018fe0160402d0326
  | 6, 2, 9 => 0xc3580502001816300000614c0980e0200198000030301a00805a064c0000180c0161083382c60000309901c01c040033000006050058101d001980003d02802c07010088c0000180c29e03808006600000c028710202840330000060840a00b0020198000030180382d14e00cc0000180c01601c0a806600000c0600b01c534033000006014071120200198000030160384785a22ac0000180c01c004a60066
  | 6, 2, 10 => 0x300581008819c1630002ae0300588902001980000302802c3c81000cc00001956016038aa806600000c061200200c0163000006030058100b455180000301854c0581000cc0000180501c05450806600000c061520200900330000060300382204801980000301802ca881000cc0000603c01c040a8030600000c0600b00e2e40330000060200580702001980000c09c02c070100e4c0000601301c040090876
  | 6, 2, 11 => 0xc0581b0200181630000060301500b0200198000030184a40581000cc0000180b036038ae006600000c0600b2b6040033000006030058890200c980000c17002c0701000cc0000180c14800425006600000c0600b02020c6a30000060500580e2b40198000030040380085a00cc000018140160401182c600000c0580e0205640330000060500580e2b001980003d0061ac0280e020c00006016016038080066
  | 6, 2, 12 => 0xc4d07d01c00403300000602c0381008201980003d00602c0d80e020c0000600b1220d831806600000c5200e00210403300000602c0703302001980000312c0500581000cc000018c601605c08006600000c0a00b0205740330000060300580717e0198000030181c007010034c000018210160402080660000000181401604002280001804c070100b40498000190180602381000cc0000180b01c040068066
  | 6, 2, 13 => 0x2680e00e0201680d30000180700701003421d800003018038b305a060c000018200160380800660000f40180c0160401c30000060500596502001980000c0164900701000cc0000181402603808006600000c0616401c00403300001802c070100b458d8001622c202c0701000cc0000187d02802c08004600000c108140161080330000060304c87c0b401980000c0165800715f00cc0000180c016578080296
  | 6, 2, 14 => 0xc05868080168193000006050058a70200b180000301802c0f82200cc0001e85601802c07010600000c0600e03c01843b000006030058070020198000030182900704d00cc0000603c01c040b3830600000c0600b02e04019300000602c1281008201980000302802c0706200cc0001081401604022006600000c2a00b02e004033000006014038010b401980000301802c0815d0cec0000180c04202c008066
  | 6, 2, 15 => 0xc0a00b01c5b803300001802c5316d0b40198000030a802c0b810064c0000180501c00450806600000c0601f020090033000006030058100460b180000301802cb601000cc0000601c01c0402d01a6000030070100b45ac0330000060500580e0440198000030280380816a00cc0000189f2540402d030600000cb480e0201680330000060080580e2d001980003d00603005807044c0000a00b01c040530066
  | 6, 3, 0 => 0x30b780b01c0400930000320300584708001980000301802c038db00cc0000180c01601c6c80660000000180c0160400228000060300701e0b401980000300402c0701000cc0000180c016038080f8600000c0600b00e040193000006150028470020198000030280380802400cc0000180c01609400806600000c368140d80400330000061ac0280702001980004e04002c0701000cc0001e80301801c080246
  | 6, 3, 1 => 0xc0280e0025d80330000063900580e0200198000032c80140701000cc000ba81401603808006600000c6600b0201280330002e80301e00e0201698000030181f405810008c0000180c04202c21006600000cb980501c04003300000602c0804100c0a58000030182900707f00cc0000180c0165c808006600000c0a00b02019c1630000065c40580707c01980000301601c0808f00cc0000180c016040b80296
  | 6, 3, 2 => 0xc0580500e0400330000060303800e04401980003d0064780600b020c0002a00b02e04022006600000c0a00b0021280330000180840581008801980000301802c038ee14ac0000180c016040bc806600000c0606100e0400330000065e00580e02001980000301802c0384200cc000019770160380805a600000c1080b00a0400330000060840a00b02001180000301802cb281000cc0002d80b0f20402d0126
  | 6, 3, 3 => 0xc0a00b02001816300001802c1d00e02001980000301802c0800f052c0000617501603808067600000c0600b00201814b0000060300597c02020d80000301802c2282200cc0000180b0c036c2d00f600000c0600b0205ec0330000060300580e2f40198000590b002c0381000cc0000600b00e0402200660000640a00b01c0400330000182900700108801980000304002c070100e4c0000180c016040190836
  | 6, 3, 4 => 0xc0580504a0400330000060300100e00201980000c026038bf05a024c0000180c02011412006600000c0580e0205f40330000182f40580e02001980003d0060300581f020c0000180c0020c0160876
  | 7, 0, 0 => 0x300580e0202e82d00670000001e80302802c0701060000303e80b01c04053006700000c0600b14e1681102c700000c2a00c01622408006700000c0600b01c08803098700000c0a00b01c04011006700000c0600b1ec0380080670001b82d80b01c0402d01270000f40180c01603808139700000c0618201603808006700000c0607d01629c0802c700000c0600b01c004c0806700000c0600b00217825006700000c061800160402d006700000c0600b01c040bf8067
  | 7, 0, 1 => 0xc0600b01c0542d006700000c0600b13204050806700000c0600e0205181200670000640600b01c0402f006700000c0618701603800806700000c060100486040302c700000c058100de1040302c700000c0600b01c6182d00670003040600b01c09c50806700000c0280e02000450806700000c0600e0c416812006700000c0598501c04020806700000c0600b02060c0302c700000c6680e020168c2006700000c0580e00260c2080670000300580e14c168110067
  | 7, 0, 2 => 0xc0600b08e00425006700000c0600b0204ac0302c700000c3e8140160400302c700000c0600b01c040c6806700000c0600b020168c6006700000cc580501c0402d006700000c0600b01c6282d00670000f40180c0160407405a70006240600b11203808006700000c0600b020168c4006700000c0100b01c0403180670000f40180b01c04050841700000c0604c01603821006700000c0607d01603811006700000c0607d01c040b5006700000c06081020168250307
  | 7, 0, 3 => 0xc0607d016038b7006700000c0600b01c0400319270000300701014c16812006700000c0600b02018cae806700000c0600b01c168c8806700000c0600b01c040c8006700000c4d00b02016825006700000c0600b01c004c7806700000c0600b01c040c7006700000c060a70201681202c700000c0600e02009003098700000c0600b01c00465806700030c0180501c04050806700000c0600b11c04025006700000c0600b02012803087700000c060b4016038110067
  | 7, 0, 4 => 0xc0606d0d816811006700000c0a00b01c040b8006700000c0600b00e04012006700000c060960160403180670000300705c0b409022006700000c0580e00217820806700000c0606d0fa1b008006700000c0600b2820380800670000300599401c04022006700000c0a00b01c0042d00670000f40180c01603808183700000c0600b01c2d42d00670000000180c0160403382c600000c0600b0681682500670000f40180c32602c07010700000c0600e0200782d0067
  | 7, 0, 5 => 0xc0600b11203811006700000c0600b01c2e42d006700000c0600b33403808006700000c0589f0201682500670006640600b01c0402d006700000c0607d01c0401200670006600180c01601c0800670000302600b01c04022006700000c0619701603808006700000ccb00b02e0380800670000300580e0205082200670000640600b08e03808006700000c0600b0201780302c7000030058dc01c04022006700000c0600b01c6542d00670000f40180c01c040121817
  | 7, 0, 6 => 0xc4080e02016820830700015c0180c01604050806700000c060b401c04012006700000c0619b0160381100670000300580e14208822006700000c0600b00e040030a5700000c0600b0022840302c70003d40600b1220d82d00670000f40180c0160380812b70000f40187d02802c0701070000f40180c0161e40805a700000c0600b01c2fc03087700000cc580b01c0f82d006700000c0600b0f20405f006700000c0580501c28411006700000c0600e0b4088120067
  | 7, 0, 7 => 0xc0588e01c04020806700000c0580e02010403087700000c0585a04412820806700000c061a401603808006700000c0584701c0042080670000300580e02068c22006700000c3e80b02012820806700000c0600b01c688d000670000300580e342680220067000030cf80b01c04031806700000c0600b01c040cf006700000c0a08101603808006700000c0600b0202840782c700000c0600b13a03808006700000c3b00b01c040ce80f700000c0600b01c040ce0067
  | 7, 0, 8 => 0xc0600b0201280306770000300580e35616822006700000c060010b412803030700000c0580e06816820806700000c0600b0021bc0302c700000c0600b01c6a82d006700000c0280e02028412006700000c0580e0206a420806700000c0608901c04012006700000c0600b01c6a02d00670001642c00b01c040d2806700000c0600b01c69c00806700000c0600b01c040d3006700000c6680b01c0405080670000f40180c0160380805e70000300580e020694220067
  | 7, 0, 9 => 0xc0600b01c040b8067700000c0600b01c1883180670000f40180c01611c0701070000f40180c0160402d15d700000c0805a09409020806700000c2a00c01605c08006700000c0600b35a03808006700000c0600b01c6b02d0a5700000c0607d0160403382c700000c0607501c0402d030700000c0600b0201bc0782c700000c0619b01c0401200670000300701014209022006700000c060bc01601c0800670000f40180c016038008a1700000c0601301c040318067
  | 7, 0, 10 => 0x1b80600b0f20402d012700000c0600b3660042d006700000c0600b01c6c800806700000c2a00b0d01002d00670000300280e00216822006700000c0600b0206c425006700000c0600b00e24408006700000c0600b03e0400300f700000c061b001c0402d006700000c0600b01c2fc2d006700000c061af01603808006700000c0600b01c1782680670000f40180c12c02c0805a70000303e97501603808006700000c0600e35c0403e006700000c35814016038080067
  | 7, 0, 11 => 0xc0580e02016820806700000c0600b01c168db80670000300580e02029831806700000c0580e02023cc7806700000cb881401603808006700000c0608101603808067700000c0600b14e0403182c700000c0600b01c040031b6700000c0580e02010403067700000c0608101c0042d030700000c0600b04401816087700000c070010b410403030700000c060130201680302c700000c0600b01c6d408006700000c2a00b0d004050806700000c0600b0206d00302c7
  | 7, 0, 12 => 0x6f00180c01603808006700000c4d00b01c0042d006700000c0600b08e03826806700000c0600b11c03800806700030c0601c01c04050806700000c0600b01c00403087700000c061bb01c0042d006700000c061ba01603808006700000c0607d01600425006700000c0a00b01c0400300f700000c0608101c04088030700000c0600b372038af806700000c0600b01c6e000806700000c059270c816820806700000c0601801c0402f00670005c40600b01c2982d0067
  | 7, 0, 13 => 0xf40180c016038081b4700000c0601301c0405f006700000c0600b0205180302c700000c061c3020168e1006700000c0600b01c088e0806700000c0600b02e03811006700000c0600b3801902d006700000c0600b1ca03808006700000c0600b01c18c1100670000304800b01c040ce806700000c0586002016820806700000c0600b01c2846a806700000c0600b0c41680302c700000c0600b01c6fcdf006700000c059bd01c0402080670001b80600b01c0402f0127
  | 7, 0, 14 => 0xc2d80b01c04050806700000c060100f83a02d006700000c0600b0202dc25006700000c0601808e03808006700000c0600e020168e3806700000c0600b020168e3006700000c0592a02016820806700000c0580e02071420806700000c0600b01c040031c4700000c0589f01c0042d00670000640600b01c1681100670000f40180c01603811087700000c060100480181608770000000182102802c0800660000f40180c0260380805a70000640607d016038080067
  | 7, 0, 15 => 0xc0606d0d80403180670000300581014c1680302c700000c060960300402d006700000c0600b01c7342d006700000c060010b412812006700000c0600e0b873012006700000c060a4038038080067000030058f601c04022006700000c0600b01c0401c006700000c0600b3967282d006700000c2a00c01601c08006700000c0600b0200181609870000300580e020604220067000030058100bc12822006700000c0580e392168e4006700000c0580e0206c4208067
  | 7, 1, 0 => 0xc0a00b01c1082d006700000c060181220402d006700000c0600e020090e0806700000ce880b01c0402d00f700000c0600b3a003808006700000c061cf01c0402d006700000c0601701c04012006700000c0600e02018c12006700000c0600b01c7382d006700000c0600b01c3b8c78a570000f40180c0160383105a70001b80600b08e03808012700002c0701030610422006700000c0600b01c1885f00670000300596001c0402d006700000c0600b01c3a4008067
  | 7, 1, 1 => 0xc5b00e02016825806700030c0601c01c0242d006700000c0600b01c040031d570007502c00b01c0402d006700000ce980b02028425006700000c0600b01c040e9006700000c0600b020018438d470000640600e0201681200670000f40180c01c04012087700000c0600b0b40880302c700000c5b00502016825006700000c0600b0201687582c700000c0607d0160400302c7000030c380b01c0402200670000f40180c01603808146700000c3e80b01c004208067
  | 7, 1, 2 => 0xc061d80160402500670000f40600b01c0405305a700000c0600e020168eb806700000c058100c612820806700000c0600e00244003030700000c0600801c0042d006700000c0600b01c0042d00670000300580e02063c22006700000c0600b01c0402d1d670000f40180c01603808098700000c0600b01c04019087700000c0580702028420806700000c0600e0b41340303070000300584702012822006700000c060b40160400302c700000c0600b01c004030677
  | 7, 1, 3 => 0x2343700c0160380805a700000c0600b37a03800806700000c0600b01c44c08006700002c070100bc10422006700000c0600b01c36c03087700000c0600b0207680302c70003d4058910201682080670000500580e02016822006700000c1087d02802c0800670007640180c01603808006700000c0603f02016825006700000c0600b01c04088006700000c0580e0202dc20806700000c0600b01c36403087700000c0600b01c0405081a700000c0600501c0242d0067
  | 7, 1, 4 => 0xc0600b0c00402d00f700000c6881401603808006700000c0600e0201f02f006700000c058050202840302c70000f40180c0160382d022700000c060100b40900302c700000c0600b1120400302c700000c0600b00e03811006700000c060bc00216825006700000c3b00b01c0402f00f700000c0600b01c2f81100670000f40180c0fa02c07010700000c0600b01c168ee006700000c070010b409020806700000ced80b01c0402d006700000c0600b0c00042d0067
  | 7, 1, 5 => 0xcb880b01c0f803087700000c0580e02023c03087700000c0600e0b8090c0806700000c0600b3c203808006700000c0600b01c004d8806700000c0580e020168f0006700000c0600b2540042d006700000c0600b3be03808006700000c0600b01c1fc2f00670000f40180c16802c07010700000c0600b01c040ef006700000c0619b0160400302c7000030058101421100302c70001b80601301c0402d012700000c0600b08e038081dd70003880180c016040030877
  | 7, 1, 6 => 0xf40180b00a038080a1700000c0600b020168030d470000f40180c01c0402d024700000c0581b01c0400308770000f40180c01622407010700000c0600701c0401200670001b80600b01c1882d012700000c0600b3cc03808006700000c3b00b08e0380800f700000c0580e3ca04020806700000c0600e0202f812006700000c061e401c0402d006700000cf180c0160402d00670000f40180c0da1b00805a70007880600b01c0402d006700002c2380e020104220067
  | 7, 1, 7 => 0xc0600b01c0242d01a700000c0600b01c0402d032700000c0600b08e0383f806700000c0600b01c7ac08006700000c0600b0203a05080670000f40180c33602c0701070000f40600b01c040508447000030f500b01c04022006700000c1f80e02016820806700000c0607d01603826806700000c0600b01c688f48067000030058100de1100302c700000c3580501c0402d00670060300580e002168031e8800000c0600b01c040031e7700000c0604701c0403e0067
  | 7, 1, 8 => 0xc0600b02018cf9006700000c0600b01c68811006700000c0600b00218c2500670001b80600b01c04009098700000c0600b01c3642d00670000f40180c016038f885a700000c2a00b08e05c08006700000c059f0020168f7806700000c0600b00e00450806700000c0600b01c040031ee700000c0600b01c1702f006700000c060140160402500670003040600b04e16825006700000c0601801c7b42d006700000c5e00e00216820806700000c061ec01c040120067
  | 7, 1, 9 => 0x300580e00217822006700000c0600b01c7dc2d1f670003d40600b1220042d006700000c0600b01c2a411006700000c0601801c16811006700000c0600b01c088fa806700000c0600b01c0045b80670007d00180c01603808006700000c0607d03003808006700000c2a00c0160400308370000300580e020168f9806700000c060a400a0380800670000f40180b02016825041700000c0607d01603834806700000c0600b01c36c2d006700000c0606b016038080067
  | 7, 1, 10 => 0x1b80600b01c1681101270007e40180c01603808006700000c0600b01c3b85288770000640600b01c04031806700000c0606101c04003087700000c0600e0b41341200670001b80607d01603808012700000c0600b0c036c2d00670003d40181401603808006700000c0600b08e01c08006700000c0600b0207e09c806700000c0600b01c10803087700000c260140160380800670006f01e80301802c0804a700000c0603f01c3b82d006700000c0607d016108250067
  | 7, 1, 11 => 0xc5b00501c0042d006700000c0580e020168ff80670000304080e02016822030700015c1e80301802c0805e700000c0600b08e0382e00670006600600b01c18c11006700000c058dd01c0405080670000300586501c04031806700000c0600b02043025006700000c0600b01c040ff006700030c0601c0e20402d006700000c059fd01c0402d00670007f00180c01603808006700015c0180c0167ec0805a700000c0600b0f204050806700000c0600b01c7e82d0067
  | 7, 1, 12 => 0xc0600e0202a412006700000c0600b02059c25006700000c060e301603808006700000c0600b01c04003204700000c0600b01c80c2d006700000c0600b01c04101006700000c060050e20402d00670003040180c01c1f02d006700000c0600b01c04100806700000c062000160380800670005880181401603808006700000cb880b01c0f82d006700000ce980b01c00450806700000c0580e02023c2d00670000304800b01c0402f006700000c0600e344040120067
  | 7, 1, 13 => 0xc0600e0fe1680303070001642c00b01c04003087700000c0589902016820806700000c062060160380800670000300588e01c0402200670000300580e0201100308770000300585a0441282200670000302600b01c0400301270000300584701c00422006700000c060a201601c08006700000c0a00b01c0402080670003040580e04e16820806700000c0580e02081420806700000c0600b01c1002f00670000303e80b02012822006700000c0581b01c0402d0067
  | 7, 1, 14 => 0xc0600b01c08803083700000c05a0901c0402d00f700000c0603f01c0042d006700000c0600b01c1690400670000300580e06816822006700000c0600b0207040302c70000000180c04202c0800660001b80600e02016812012700000c0600b01c3d02d006700000c0600b02e0400302c700000c0600b02018c0302c700000c0600b01c04103806700000c0600b01c3b82d09c700000c0580e00218c20806700000c0600b01c7940080670002680580e020168220067
  | 7, 1, 15 => 0xc060bc01c16826806700000c0600b02016906006700000c0618700a0380080670000304800b08e0380800670006f00180c0160380820b700002c4f80e02016822006700015c1e80301802c23810700000c0607d01c1d00800670000640600b0201680302c70000f40180c01604016087700000d0500b01c0402d00670006f01e8030160380804170000000185401605c08006600000c0600e0207dc2d03070006600600e02018c12006700000c3e80b01c108208067
  | 7, 2, 0 => 0xc0600b01c83c2d006700000c0600b01c1082d00670000000180c01601c0800660000300805a09409022006700000c0600b17e1680782c70000f40180c0160042d04a700000c0600b020284ae806700000c0600b1323b82d006700000c0600b08e03820006700000c2a00b0d00402f806700000c0600b01c04107006700000c0600b01c1080306770000000180c14803800806600000c0580e0204302080670000f401a0d01802c07010700000c0a00b01c040220067
  | 7, 2, 1 => 0x1f40580e02010422006700000c0607001603808006700000c0580e02059c20806700000c0600b01c6810980670000f40180c016038081c1700000c0600b01c04109006700000c0609601604050806700000c0600b0201681c006700000c0600b01c3b82d0a5700000c0600b4220042d00670000f40180c01605c0701070000f40180c0160380806370000300701014c1f02d006700000c0606101c0402d006700000c0a00b01c04013806700000c0600b01c040032107
  | 7, 2, 2 => 0xc058100b41040782c700000c060610c00402d006700000c0607d01c0403e006700000c3b00b01c1681100f70008541e80301802c07010700000c0607d01c42411006700000c0612001c04003030700000c0600b0e20402d01a700000c3b07d0160380800f70000f40c80c0160380805a700015c0180b02016820806700000c0600b1221002d006700002c0705a04410422006700000c058010b41040302c700000c0600e02009003083700000c06214016038080067
  | 7, 2, 3 => 0x300580e02016822006700000c060210fa02c08006700000c0607d0160383f806700000c0600b0201680d116700000c0600e0b80042d006700000c0580e02023d0b806700000c0600b01c8582d006700000c0606d0160402d03270000300580e02011003067700015cde00301802c0800670000300580e14c1902d006700000c0600b01c0242f0067000030070010b411003030700000c0600e0f816811006700000c7f00b01c04050806700000c0a00b01c040320067
  | 7, 2, 4 => 0xc0600b43a038080067000030059bd01c04022006700000c4d00b01c040a1006700000c0600b01c87008006700000c0600b00286c2d006700000c060d101603808006700000c0600b1320042d006700000c0600e0b809003087700000c0601401603800806700000c0600b01c00502806700000c0a00b01c04003023700000c0600b01c8682d00670001642c00b01c0402d0067000030059270c816822006700000c0600b01c8642d006700000c0600e0201690c0307
  | 7, 2, 5 => 0xc0607d01601c08006700030c0601c0201682500670006f01e80301802c07001700000c062200160400302c700000c0601301c04050806700000c0600b34400425006700000c3b00e0201681200f700000c0621f0160380800670000f40180c0160402d02c700000c0600b00e0400302c70000380805a0481042200670000300586002016822006700000c0600b01c18c26806700000c0600b0202f80302c700000c0600b01c8782d00670000f40180b01c0042d0417
  | 7, 2, 6 => 0xc0600b01c1a4e0806700000c0600b01c00486006700000c0600b01c1691300670000300580e0206c422006700000c0600b01c89408006700000c0600e0fe16812006700000c0580e0202851200670000300592a02016822006700000c0600b0b43542500670000f40180c01688c0805a70000000180c01609408006600000c0600b44416910806700000c0600b00e16811006700030c0180c24003808006700000c0600b01c04062806700000c0600b08e038048067
  | 7, 2, 7 => 0x1b80600b01c04031812700000c061200160381100670000f40180c01601c0701070000640601801c0402d006700000c0600b01c0400322b70000f40180c016038080be700000c0600b01c04115006700000c0600b01c04003229700000c0600b01c18850806700000c6300b0201680782c700000c0600b01c04114006700000c0600b02067425006700000c0601801c04031806700000c0607d0160382e006700000c0600b03e0380800670000300580e020169138067
  | 7, 2, 8 => 0xc0589f01c04118006700000c0580500e04050806700000c0600702016812006700000c0600b0b41340302c700015c0180c0160042d006700000c0600b020814030d4700000cb883f01c0f82d00670000303e80b01c00422006700000c0600b01c004b380670001b80600b11203808006700000c0600b0208bc50806700000cc381401603808006700000c0600b01c04117006700000c2d80b02016825006700000c0600b01c04116806700000c0600b01c041160067
  | 7, 2, 9 => 0x300580e02029850806700000c0600e0b816812006700030c0e00e02016820806700015c1e8030181f405810700000c0600b3440400302c700000c0580e0201691a006700000c0580e02010519806700000c0a00b03803808006700000c0600b01c04003232700000c0600b14e0405082c700000c0580e3440042080670000300580702028422006700000c062310160380800670000304083c01c0402d030700000c2a00c01604037806700000c0600b0021680782c7
  | 7, 2, 10 => 0xc0600b0202a40302c70000300580e0202dc22006700000c0600b01c0411b006700000c060180201680302c700000c5200201603808006700000c0600b46a0380800670000300583c01c0400308770000304800b01c16811006700000c0580e0b435420806700000c0604c0160380800670060302c00b01c0400308380000304807d01603808006700015c1e80301802c2d0227000030058100c612822006700000c0600b03a0380800670000300580e0206b02d0127
  | 7, 2, 11 => 0xc0600b0201682501a700000c0600b0c81691d006700000c0600501c00403087700000c0614001c0402d006700000c062390160380800670001b80600b0201680902c700000c0580e0206742080670000f40180c0160382d04d700000c0600b01c28411006700000c0600b01c0d82f0067000030070010b409022006700000c0600b01c8e02d006700000c0607d01603820006700000c0600b01c8dc2d006700000c0612001c0401200670000308080b01c0402d0067
  | 7, 2, 12 => 0x8f80600b01c0402d00670000304800e0201681200670008f40600b01c0402d006700074c0580e02028422006700015c1e8030180402d02470002d80280e0201682200670000f40180c016038d101070004380600b01c09c2d006700000c0600b01c040d1806700000c0600e0201691e00670006600600b02018c0302c700002c1e09f01c0402d006700000c0600b01c44800806700000c0600b0e20402f006700000c0600b01c8ec1100670000306884e016038080067
  | 7, 2, 13 => 0x1b80600b01c0405f012700000c0600e02028412006700002c070100c61042200670000300580e3ca04022006700000c0600b08e0381b006700000c0613701603808006700000c0600e08016812006700000c0600b01c6ac2d006700000c0607d48003808006700000c0600b01c1bc11006700000c0606d0d804050806700000c0600b01c0411f80670000f40180c016038080a9700000c3b0140160380800670000f40180c0300380805a700000c2a00c01611c110067
  | 7, 2, 14 => 0xd2200b01c0402d00670000300580e0201692180670000f4cc00c01603808063700000cb880c01c1f02d006700000c0600b4840380800670000301f80e02016822006700000c0600b0200184182c700000c0600e0201f031806700015c1e80301802cf885a70000000181401604025006600000c0600b06e03808006700000c2a00b0d00042d006700000c3b00b01c0403180f700000c0600b02003c16093700000c0600b0201289c806700000c0600b01c169208067
  | 7, 2, 15 => 0xc0600b01c9242d006721c00c0600b01c9202d006800000c0581014212820806700000c0600b01c68826806700030c0601c01c0042d00670000312380e02016822006700000c0607d01603804806700000c2a00c08e04012006700000c0580e0201682081a70000300583c01c0402d006700000c0600b01c1fc31806700000c0600b1220d82d006700000c0600b48c0380800670000305e00e00216822006700000c0600b01c04003245700000c0600b0d00402d0327
  | 7, 3, 0 => 0x2c0805a0821100302c700000c0600b01c004ce806700000c0600b01c2e42f006700000c0600b01c0412700670000f40180c01603808083700000c060a401c00431806700000c0600b01c9342d006700000c0600b10c0402d006700000c0601401603821006700000c0600501c0042d006700000c0600b01c04126006700000c0624b01603808006700000c0600b01c0412500670000f40600b02016825044700000c0a00b14e03808006700000c0600e0201bc120067
  | 7, 3, 1 => 0xc060a401c04000806700030c0604c0160380800670000300583c2540402d006700000c06010094090c0806700000c0580e0204e42080670009440580e02016928006700000c060100f81680302c700000c2d80b01c0042d006700000c3b00b0201680782c70001640180c01601c08006700000c0607d0204240302c700000c0600b02060c25006700000c0600b00e05c0800670000000180c01604003029600093c1e80301802c07010700000c0600e0bc088120067
  | 7, 3, 2 => 0xc0a00b01c04003087700000c0600b01c9582d006700000c0600b01c5d811006700000c0600b0204ac25006700000c0600e00216803255700000c3e81401604025006700000c0600b08e0385a806700000c0600b4a803808006700000c0600b0fe1680302c700000c0a00b00a03808006700000c0600e01216812006700000c0600b01c17031806700000c0600b01c04003023700000c0600b01c94c00806700000c0600b01c04129006700000c36814016038080067
  | 7, 3, 3 => 0xc0600b01c0402d0da700000c0600b0205c0ae887700000d2d80b01c0402d006700000c058101d01682080670000f40580e02016820844700000c0604701c08812006700000d2d00b01c0402d006700000c0600b01c04003259700000c0600b08e0385c80670000300580e00218c22006700000c0580e0209602d00f70000300589902016822006700000c2a00b0d00402d03270000300a00b01c04022006700000c0600b01c0400325770000300580e020814220067
  | 7, 3, 4 => 0xc0580501c0408600670009880580e02016930806700000c0600b01c04019260700000c0a00b01c0408480670006f01e80c01603808044700000c0600b02017825006700000c0600b01c97c2d006700000c0600b01c0d8a3006700000ce980b02e0380800670000303e80b01c1082200670000f40180c01c0403e05a700000d2f00c01611c08006700000c0600b01c0412e887700000c0600b4b80380800670000f40180c0fa03808109700000c0600b01c040840067
  | 7, 3, 5 => 0xc0607d1ba03808006700000c0600b0b81680302c700000c0607d0162a808006700000c0600b00228425006700000c060d10160380807270000300583c01c040a8006700000c0600e0205d81200670000300580e02043022006700000c060a401603811006700000c0619b01c040e080670000304800b01c04031806700000c0600b01c0042d01a700000c0580e02060c2080670000f40180c0160383f85a700000c2a00501c0042d006700015c1e80301802c080637
  | 7, 3, 6 => 0xc0626901603821006700000c0587902016820806700000c061200160400302c70009a00600b01c0402d006700000c061a412c02c08006700000c062670160380800670008542b83d00603005810700000c0626601603808006700000c0626501c0042d006700000c05a6401c0402d006700000c0600b01c10031806700000c06120016038ae006700000c0618701603808006700000c0600b01c04022806700000c0600e4c616812006700000c07010048604208067
  | 7, 3, 7 => 0xf40180c01601c0805a700000c0600b01c9ac11006700000c0607d0160381b006700015c0600b02016822006700000c0600b01c36cce80670000640600b01c040508067000030058010b41100302c70000640600b01c1002d006700000c058050201680782c70000300580e02059c2200670006600604c01603808006700000c0580e0204ac2080670000300583c01c0402d030700000c0580e07c16935006700000c0606b00a03808006700000c0600b01c2fc2f0067
  | 7, 3, 8 => 0xf40180c0160382e05a700000c0600b01c9bc11006700000c0a00b01c0402d006700000c0600b24e01c08006700000c0600b0e216811006700000c060a401c0401200670000000181401603800806600000c0607d0161c408006700000c6c01401603808006700000c0a00b01c04003067700000c0600b01c0049c8067000030058100b41100782c700000d3700b01c0402d006700000c0626d01c0402d006700000c2d80b01c04136006700000c0a00b01c040030127
  | 7, 3, 9 => 0xf40600b01c0042d044700000c0600b0801680302c700000c0607d0ea03808006700000c0580e0022842080670009c80180c0160387705a700000c0600b08e0385f806700000c0600b01c48c2d00670000f40180c24002c07010700000c0600b01c0413880670001500c80c01611c0800670004c00180c0160380805a70000304800b0201680302c700003005a7001c04022006700000c0600b01c4502d00670000302c00b11203808006700000c0580e020178208067
  | 7, 3, 10 => 0xc0600e02009003279700000c058100b457420806700000c0607102016812006700000c0608101c04018087700000c0580e0201693c006700000c2a00c01627408006700000c7900b01c0402d006700000c0600e06c16812006700000c0600b01c9dc2d006700000c0600b01c0413b006700000c0600e0209ac12006700000c0600e0200913a806700000c0600b0202840302c700000c0600e0209d012006700000c0600b01c9cc2d006700000c0600b0023a02d0067
  | 7, 3, 11 => 0xc0600b01c2e403098700000c0600b04412803087700000c4b00b02016820806700000c0600b0360380800670000f40180c0160393d810700000c0600e002090c0806700000c0601302016825006700000c0600b0206d02500670000f4060900160380805a700000c0600b01c69c08006700000c0600b30a03808006700000c0600b01c9e82d006700000c0600b01c004c1806700000c0584701c04020806700000c0600e0209bc12006700000c0600b01c024318067
  | 7, 3, 12 => 0xc0600b01c00495806700000c0600b01c0413f006700000c3e81401603800806700000c0600b01c0d003087700000c0600b0f20042d00670000f40180c016038080a1700000c0607d0160385a806700000c0580e4fa16820806700000c4089f01c0402d03070004380600b01c4342d006700000c061ea0160380800670000f40180c0160382005a70000300580e1722982d006700000c4d00b01c04003087700030c0600e0201689a806700000c0600b01c1693e0067
  | 7, 3, 13 => 0xc0606101c040ce806700000c0600b01c17c11006700000c0600b01c04141006700000d4080b01c0402d006700000c0600b0c416825006700000c0589f01c04003087700000c0607d01c08812006700000c0607d0160385c80670000302600b01c24408006700000c0a00b01c1a008006700000c0600b0bc0880302c700000c0600b01c0400906770001500586802016822006700000c0600e00216809030700000c0600b01ca002d006700000c0600b0209fc0302c7
  | 7, 3, 14 => 0xf401a8501802c07010700000c0600b13a0381100670000300580e0b435422006700000c0600b1725b42d006700000c5b18700a0380800670000f40180c0160380806f70000300596008e03808006700000c0601009409003087700000c0600b0121680302c700000c0600b01c0042f006700000c0600b01c0414200670000f40185401802c2381070000300580e34400422006700000c0600b02051825006700000c0600b01c5c011087700000c0600b01ca0c2d0067
  | 7, 3, 15 => 0xc0608101c0402d03070000300580e0206742200670000f40180c0160382f022700000c0600b08e0880302c700000c060100bc0900302c700000c0600b5100380800670000300581014c16825006700000c0600b01c28426806700000c0580e04410403087700000c0980e02016820806700000c0628701603808006700000c0580e0206d020806700000c0600b02012803098700000c0600b3961902d006700000c0580e020a182d00670000f40180c01601c080067
  | 7, 4, 0 => 0xf40180c0160380485a700000d4680b01c0402d006700000c0600b08e03800806700000c0600b01c169460a5700000c0607d01604025006700000c0600b002168ae806700000c0600e0205c012087700000c0600b01c6e008006700000c0600b01ca2c11006700016c0580e02016822006700000c0600e00201818087700000c0600e02017c12006700000c0600b01c5982d006700000d4500e00216820806700000c0628901c1686a806700000c0600e172168120067
  | 7, 4, 1 => 0xc0600b01c0d02d00670000300581301c0402d012700000c0600b01c040d4806700000c0600b0205d80302c700000c060960160042d006700000c0601801c04050806700000c0600e5200402d006700000c0609d01c04012006700000c0600e0021680328f700000c0600b14e0414702c700000c0601801c1002d006700000c0580e0c416820806700000c4d00b01c0402d006700000c0600b24e19003087700000c0600b11c03808006700000c0600b0b4088250067
  | 7, 4, 2 => 0xc5b01401603808006700000c0600e0f81902d00670001b80600b01c04050812700000c060812540402d030700000c6680e02028412006700000c0600b020178030d470000f40180c01611c0702270000f40180c01c0402f024700000c060470200900302c70000300583c01c040b3806700000c0581011e3a02d006700000c0701004810403087700000c0600b0c004003087700000c0580e02051820806700000c060b401604025006700000c0629101c0042d0067
  | 7, 4, 3 => 0xc060100b412812006700000c0600b11204025006700000c0600b25404003087700002c0701014c16820806700000c0600b0e204031806700000c0600b01c0402f032700000c2a00c03011c08006700000c058a70201682082c700000c0580e02010403098700000d4901401603808006700000c0600b01ca3811006700000c0607d0160385f806700000c0600b01c5a02d006700000c0600b01c0d831806700000c0589f01c0402d006700000c0607001c040030127
  | 7, 4, 4 => 0xc3e80b01c04020806700000c0600b01ca4c2d006700000c0619b0160402500670000300581014212822006700000c0600b01c36c2f006700030c0601c01c040a1006700000c0600b01c0400302d700000c0580e020284258067000000018140160382100660000f40180c01603808176700000c0600b01c3642f006700000c060a40160400302c70000300580e0201682201a700000c0580e02028497006700000c0600b01c3a408006700000c05805020284250067
  | 7, 4, 5 => 0xc5a00b01c04020806700000c0600e00216803030700000c0600e020a3812006700000c0a00b01c3b80800670003880180c0160402f006700000c0600b02016822806700000c0a00b01c1b008006700000c0601301c0042d006700000c0600b01c004da006700000c0589f2540402d006700000c0600b01c0414a806700055c0600b1220402d006700000c0580e52816820806700000c0600b08e040030d470000f40180c08e03808024700000c0580e0b4088208067
  | 7, 4, 6 => 0x302706d01603808006700000c0600b08e0386c80670000000a00b01c0402200660000f40180c14802c0701070000300580e0204e422006700000c0600b1dc3a02d0a5700000d4d00b01c1694c80670000314c00b01c0402d006700000c0600b06c1680302c700000c0600b0209ac0302c700000c0600b08e03808032700000c0600b01c04003067700000c0629701603808006700000c0600b0202854b00670006f00180c01603811006700000c0600e17e168120067
  | 7, 4, 7 => 0xc0600b01c004a300670003d40600b12204003087700000c0600b01c0414e00670001d84800b01c0402d00f700000c070100b409020806700000c0588901c04020806700000c0a00b01c04003030700000c0600b1220402d032700000c0600b53603808006700000c6882001603808006700000c0600b00e04003029700000c0600b08e0386d806700000cb880b01c0f82f006700000c3686c02016820806700000c0600b0209bc0302c700000c0580e02023c2f0067
  | 7, 4, 8 => 0xc0580e020a7c20806700000c3e81401603821006700000c0600e0c60881200670000f40180c0160381b05a700000c0600b01ca782d006700000c0600b01c040e2806700000c0600b01c2e431806700000c3b00b01c0405080f70000f40180c0160380826b7000030058101d01682200670006f00180c01c04012006700000ccd80b01c04020806700002c0701014210422006700000c0600e03c1680300f700000c0600e002090030877000a740180c016038080067
  | 7, 4, 9 => 0xc0600b0207e003083700000cb880b08e0381f006700000c5b00501c0400308770000f40180c0160380826f700000c0584701c0404780670000f40180c0161c40805a70000300580e14c0042d006700000c0607d0160880302c700000c0600b14e0042d02c700000c0600b01c040d8806700000c0600b01c00403098700000c0a00b01c04000806721c00c0600501c0042d006800000c062a10160380800670000f55000301802c0805a700000c0600e0201f0508067
  | 7, 4, 10 => 0x300701004860422006700000c4d00b01c0415300670060300580e002168032a5800000c5b00501c0d02d006700000c0607d19c0380800670000000186b00a03808006600000c058100b4a902082c70000300580e54616822006700000c0600b01c040a101a70000f40180c30002c0805a700000c0600b01c2fc61006700000c0600b5440402d00670000300580e02060c22006700000c0600b01c1fc50806700000c061280160380800670000640600b01c0402f8067
  | 7, 4, 11 => 0xc0580e0201682900670000300580e0204ac2200670001f40a00b01c0402200670000300587902016822006700000c0600b01caa42d00670000300580e02029954006700000c0600b01c3b82f0a5700000c0606101c0402f006700030c0181401603808006700000c0600e002168b5006700000d4500e02016897006700000c0580501c04095806700000c0607d01603800806700000c0600b01c1082f00670060300580e020168031e880000300580e54e168220067
  | 7, 4, 12 => 0xc0600b02017c0302c700000c0600b02e04025006700000c0600b02018c25006700000c0605a0440900302c700000c062ad0160402d02c700000c060bc01c00403087700000c0600b1721680302c70000f40180c0fa02c07022700000c0607d0200900302c700000d5600501c0402d006700000c0600e02009155806700000c060b401603800806700000c0603f01c04003087700000c0600b0ca1902d006700000c0600b01c44011006700000d5500b01c0402d0067
  | 7, 4, 13 => 0xc0600e00216812006700000c0600b1120380080670001642c00b01c0402f006700000c0600b08e0382100670000302700b01c0402d00670000300580e0201782200670000300581c01c0402d01a70000640600b0201682500670000f40180c01604025087700000c0600b01c17050806700000c0606d0d80042d006700000c0600b0205c01608770000300580e020ac022006700000c0600b020128e0806700000c062af01c0402d00670000300580e020169570127
  | 7, 4, 14 => 0x3040180b01c23c2d006700000c0600b01c2fc31806700000c0581008201816087700000c0600e002168032b4700000c0619b0160380080670000300580e00228422006700000c0600e02044012006700000c0580e020169598067000030e880b01c0402d012700000c0600b08e038770a5700000c0606108e03808006700000c0600b01c04159006700000d3481401603808006700000c0580501c00450806700000c0600b13a0400302c700000c0600b01cac42d0067
  | 7, 4, 15 => 0x30058100b457422006700000c0600b01c0782d006700000c058010b412820806700000c062b701603808006700000c0600b01c0415b00670000000180b03603808006600000c0a00b01c0401200670000f40180c0160380805f700000c5b00501c0402d006700000c0600b0b4088030d470000f40180c01c1681102470000f40180c0160385c85a700000c0607d016040030d470000f40180c0fa03808024700000c0600b0201695a80670000f40180c0160402f02c7
  | 7, 5, 0 => 0xc0580e02070420806700000c0600b04412902806700000c0600b01c0055c806700000c0581701c04020806700000c0580e02018c2080670000f40180c0162740701070000304800b01c04050806700000c0600b01c08803093700000c0600b01c040032b870001642c00b08e03808006700000c0600b01c16811032700015c1e80301802c080a170000300584701c04022006700000c0600b01c9602d0a5700000c0607d01603808032700066001814016038080067
  | 7, 5, 1 => 0x1b80180c01601c08006700000c0606b01603811006700000c0603f01c0402d00670000300580e14c168030a5700000c0600b01c10050806700000c0607d0160386d806700000c0600e57416812006700000c0600b00e0401f006700000c0600b13204003087700000c058680201683f006700000c0a00b01c040030a5700000c0607d0160386c806700000c061d80160380800670000304b00b02016822006700000c0580e17e0f82d00670003040600b01c09c030877
  | 7, 5, 2 => 0x640600b01c0415f806700000c0624701c0402d006700000c0600b01c0415f006700000c0600b01c0415e80670003880180c0fa02c08006700000c0600b17e1680302c700000c0600b020a380302c700000c0600b57803808006700000c0600e02016896006700000c060100b4090030d4700000c0600b0201295d806700000c060bc01c0042d00670000f40180c01611c0802c700000c0606d0160380807270000640580e0201682080670000f40180b01c040208877
  | 7, 5, 3 => 0xc0600e0b817812006700000c0608101c040b3830700000c060100948141200670000000180c0160401c006600000c0606d0d83642d006700000c0600e02009003093700000c2a00c01611c20006700000d6100e02016812006700000c0600e020168120327000b040600b01c0402d00670000f40180c0160402d04a700000c0600b00e04025006700000c0600b0202f8250067000b000180c0160402d02c700002c0701014c23c2d00670003880180c016168110067
  | 7, 5, 4 => 0x300580e0206d022006700000c0600b01c08803204700000c0600b01c0402d2c6700000c058100b41040302c700000c0600e1b616812006700000c0600b01c0d086006700000c0606b01c04012006700000c0580e11e168110067000b140600b01c0042d006700000cb887d0160381f006700000c0600e1b216812006700000c3e80b01c04047806700000c5e01401603808006700000c0600b01c16962006700000c0600b4220402d006700000c0580e002b0c2d0067
  | 7, 5, 5 => 0xc0600b02003c16087700000c062ca0c203808006700000c0600b0c60880302c70000300e00e0201680903070003880180c02016812006700015c0180c0160400308770006f00180c0160400302c70000f40180c0160385f85a70000300580e04411003087700000c062c90160402d00670000f40180c0160380828e700000c0600b59003808006700000c0600b00201816087700000c062c70160380800670000300980e02016822006700000c0601801c0402f8067
  | 7, 5, 6 => 0xc060140160380800670003040600b01c09c2d006700000c0604701c17012006700000c0600b01c02450806700000c0600b08e0402d032700000c0600b01cb4c11006700000c0a00b01c04021006700000c0600b01c040032d2700000c06132016038080067000b440600b01c16968006700000c0600b01c16967806700000c062ce01c0402d006700000c0600b59a0402d00670000300580e020b30220067000b2c0180c01c0042d00670001b80600b01c2e42d0127
  | 7, 5, 7 => 0x300580e1dc2982d0a5700000c0600b01c004e080670000f40180b01c0402d041700000c2a00c1a202c08006700000c062d401c0042d006700000c0580701c04020806700000cb880e07c16812006700000c0701011e16812006700000c0600b02e03800806700000c0600b00e04024006700000c0a00b01c24408006700000c0600b01c00431806700000c0580e0202f82080670000300580e0c416822006700000c0589f01c040b3806700000c0600b0b4134250067
  | 7, 5, 8 => 0x16c0580e02016803012700000c0600b01c0402d072700000c0607d0c203808006700000c0614008e0380800670006f01e80301802c0701070000000180c01601c1100660000300701004811003087700000c0607d0160382100670000640600b01c0042d00670000f40180c01603800887700000c0600b34404025006700000c0600b01c1696b00670000300580e02051822006700000c0600e02009003204700000c0613a01c0402d006700000c062d501c0402d0067
  | 7, 5, 9 => 0xc0600b01cb682d006700000c0600b5b20402d00670001b80600b02016825012700000c0600b0207480302c700000c062d801c0402d00670003d40600b112038080067000030058a70201682202c70000300580e02011003098700000c0604e01603808006700003005ad701c0402d012700000c0600b0202a425006700000c060180201682500670000f40180c01603831822700000c0606101c16811006700000c060100c60900302c700000c0607d016038770a57
  | 7, 5, 10 => 0xf40180c01c04031824700000c0600501c0042f00670001642c00b01c16811006700000c0600e08416812006700015c0180c0160402d00670000000180c00e0401200660000300580e0b40882200670001642c07d01603808006700000c0580e0b413420806700000c0600b0021680302c700000c0600b01cb702d00670000303e80b01c0402200670006600600b02018c25006700000c0600b01cb6c2d00670008f80600b08e0380800670000300583c01c0402f0067
  | 7, 5, 11 => 0xc0600b01c0403183270000f40180c0161681102c70002400580e0201680300f7000b7801aad0160380805a700000c0a00b01c0402900670000f40180c0fa02c0802c700000c0580e34404020806700000c060d10160381100670000305a00b01c04022006700000c0600e1dc168120a5700000c2a01401603808006700000c2a00b0d004003087700000c0600b0204400302c700000c0600b5ba03808006700000c0600b0201680782c700000c0600b02018c030d47
  | 7, 5, 12 => 0xc0600b01cb902d006700000c0600e0b816971806700030c4d01c01c0402d006700000c0600b01c0417100670000303686c02016822006700030c0601c01c04003087700000c0600e020b8412006700000c0600b02012803083700000c0580e0202a420806700000c0c00e02016820806700000c2a00c0163700800670000300583c08e038080067000b800180c01603811006700000c0600b08e7e011006700000c0600b4e003808006700000c0600b01cb7c2d0067
  | 7, 5, 13 => 0x30070100b409022006700000c0606101cb942d00670000300588901c04022006700000c0600b01c684af806700000c0600b01c36c3180670003040600b01c09c5b80670000f40180c0160380085a700000c0600b0203a0c7806700000c0600b00e03800806700000c0600b01c35403087700000c0600b01c0045f00670000640600b01c0402d032700000c0600b01c36431806700000c0600b02028403029700000c0600b254040b3806700000c0600b3280409c8067
  | 7, 5, 14 => 0xc0600b01c448080067000030cd80b01c04022006700000c0613401c0402d006700000c0600b0b40897300670006600580e02018c2080670000f40180c01603808110700000c060d10da1b008006700000c0600508e03800806700000c0600b01c040a500670000300580e36208822006700000c0580e07c1680309c700000c0600b01c1689f006700000c0600b1320405b80670001642c00e0201681200670001b80580e02016820812700002c0280e020284220067
  | 7, 5, 15 => 0xb800180c01c0401200670005d00180c1020380805a700000c060470207e012006700000c2d80b01c04003087700000c0600b02016974806700000c0600b01c040b808370000f40180c0201681202c7000ba02c00b01c0402d006700000c0600b01cb9c00806700000c0600b08e04003032700000c0600b01c0d850806700000c0600501c0d02d00670000300588901c0401380670003880180c01604031806700000c0609600a0042d006700000c060d101c040120067
  | 7, 6, 0 => 0xcb880b01c23c2d006700000cb880b01c0f831806700000c0600b5d80402d006700000c0580e02023c31806700000c3b00b0201682500f700000c0600b02001816093700000c0607d02042425006700000c0600b01cbac2d006700000c0600b01c04175006700000c0600b0201681902c700000c0600e0204e02d006700002c0805a09410422006700000c0600b00e68408006700000c0600b0e204050806700000cab80c01611c08006700000c06137026038080067
  | 7, 6, 1 => 0xc0600b1b61680302c700000c0606b0160400302c700000c0600b01cbc06c806700000c0580e02010403083700000c0600b1b21680302c700000c0600b328038110067000bbc0604c01603808006700000d7700b01c0402d006700000c0607d01c17012006700000c3e80b01c0411a006700000d7680b01c0402d006700000c0600b01c0400307270000300701036209022006700000c0600b2bc01c08006700000c0600b08e5f008006700000c060100f8168250067
  | 7, 6, 2 => 0x30c0601c01c0402d006700000c3b00b01c2fc2d00f700000c0600b01c68800806700000c5b00501c04086006700000c0600b01c05450806700000c0600b01c040032f3700000c062f20160380800670000f40180c0160402d0d4700000c0600b2f80402d02c70000301e00e0201680303070000f4019e301802c0805a700000c0604c01603811006700000c0600b0fe16825006700000c0600b01c50811006700000c0600b1b803811006700000c0600b5e20402d0067
  | 7, 6, 3 => 0xc0581011e1680302c70000f40180c0160386c85a700000c0619401c04012006700000cb880b01c1697b00670000f40180c01604025205700000c0a00b01c0402f006700000c4d00b01c0402d01a700003005af502016822006700000c0605801601c08006700000c0600b01c5f82d006700000c0600b01c0400d087700000c0600b01c00454806700000c0600b01c1686a806700000c0601801c0042d00670000f40180c01603808093700000c0600b01cbd02d0067
  | 7, 6, 4 => 0xc0600e0b41346a806700000c0609630e02c08006700000c0600b02001816204700000c0600b01c108e0806700000c3e80e02042420806700000c0604c01c04012006700000c0600b01c10831806700000c0600e02050812006700000d7c00b01c0402d006700000c060dc01c0401200670001b80600b01c0042d01270000f40180c0160386d85a700000c0600b01c69411006700000cb880b07c1680302c70000f40180c0d602c07010700000c0600b0201697b8067
  | 7, 6, 5 => 0xf40180c016bec07010700000c0400b01c04050806700000d7d00e0201682080670003040180c01601c0800670000300581008801816087700000c2d80b01c0402d006700000c0600b0b816825006700000c0603c01c0402d030700000c0600b01c3b8318a5700000c062f901c0402d006700000c070100f81682080670006600600b01c00431806700000c1006d01603808006700000c0606101c04031806700000c0600b0e20242d00670000f4fa00301802c070107
  | 7, 6, 6 => 0xc0580502e03808006700000c0600e34268012006700000d2207d01603808006700000c0600b01cbf42d006700000c062fc0160380800670007e41e80301802c07010700000c0612001604025006700000c0600b1e81680302c700000c0580e0fe16820806700000c0600b01c94c08006700000c0600b0c0040ce80670005d00180c01c0042d006700000c0600e1420881200670003881e80301802c0805a700000c0600b01c2e450806700000c0600b01c1002f8067
  | 7, 6, 7 => 0x300580e0207042200670001642c00b01c0403180670000303e80b0780380800670000640580501c0402d00670000300581701c0402200670000300580e02018c2200670000f4019710160381f05a700000c0600e02069412006700000c0600b01c0418100670000f40180b01c0404785a70000300589102016980806700000d8000b01c0402d006700000c0600b5fe03808006700000d7f00b01c0f82d0067000030058010b412822006700000c0a00b08e038080067
  | 7, 6, 8 => 0x304800b02016825006700000c0580e020c1820806700000c0600b01c04007883700000c0600b0841680302c700000c0580702016820806700000c0600b0203a00308770000f40600b01c04022087700000c0600e0200911f806700000d8280b01c0402d006700000c0600b01c04182006700000c0600b01c0040308370000300581c1120380800670000f40180c0160380820470000300583c01c1681100670003040600b13209c2d006700000c05b0301c0402d0067
  | 7, 6, 9 => 0xce980c01601c08006700000c0600b6120402d006700000c0600b02028425006700000c0580e0b816820806700000c0600b08016825006700000c0600b01c0402d01a700000c0580e02016984006700000c0601801c0402d032700000c2a00c0163d808006700000c0600b1dc168160a5700000c0580e60e0402d006700000c0605801609408006700000c0607d00a0380080670000f40180c0160403182c700000c060610201680302c700000c0600b01c6b8080067
  | 7, 6, 10 => 0xc3b00b01c0042d00f700000c0607d01c0048480670000f40180c0160382105a70000001e80301802c038106000030058100b41100302c700000c0600b00e04011006700002c070010b410422006700000c0600b01c0418680670000301e00e02016812006700000c0600b01c04186006700000c0630b01c0042d006700000c9000b01c04020806700000cc580b01c9202d00670000000180c01607c08006600000c0600e02073012006700000c0630a01c0402d0067
  | 7, 6, 11 => 0x181401603808006600000c0608101c0402f030700000c0600b01cc4008006700000c060d10160400302c700000c0600e02009187806700000c0600b01c0409c806700000c0600b01c2fc50806700000c0630e01603808006700000c1000b01c0402d006700000c0600b00e0401c006700000c0600b01c0402900670000f40180c0c20380805a700000c0600e0f80042d006700000c0600b0f204003087700000c0600b4341680302c70001642c00b0201680302c7
  | 7, 6, 12 => 0xc0580e08016820806700000c4d00b01c0402f006700000c0600b1ec03811006700000c0600b0203140302c700015cde03d00603005810700000c0600b01c04003312700000c0600b01c088c0806700000c0600b0bc0882500670000300580e04e16803115700000c0580500e03808006700000cb880b01c0f85480670002400580e020168208067000b800180c0160400302c700000c0600b01cc4408006700015c1e8030160402d041700000c0607d016038080da7
  | 7, 6, 13 => 0x300580e0206c58b006700000c0600b01c1698a8067000030058103621100302c70000300980e0201680301270000f42c8580160380805a700000c0600b01c0d02f006700000c0580e3060882080670000f40600b01c0402d044700000c0600b01c040a600670000300580701c04022006700000c0600e002168c2006700000c0580e0202842080670000300580e0202f822006700000c0600e0b818c12006700000c0600b01c0402d3147000c4c0600b01c0402d0127
  | 7, 6, 14 => 0xc6300c01611c080067000b801e80301802c07010700000c0600b01c040c180670000f40180c01611c081f8700000c0619301603808006700000c0589f01c0402f006700000c0600b00e040b800670000300580e020298c7806700000c0608108e03808030700000c0580e020c6020806700000c061870160381100670000f40180c1a202c07010700000c0600b00e0042d006700000c0600b0121682500670060300580e00216803115800000c0600b01c0418b8067
  | 7, 6, 15 => 0xc0600e020c6812006700000c0600b01c63c11006700000c4d00b08e03808006700000c060f601c04012006700000c0a00b01c0400302c700000c0600b01ca9c2d006700000c0600e020090c0806700000c0600b08e08825006700000c060100bc12812006700000c0580e0201bc2080670000300580e0c416803012700000c0600b01c68821006700000c0600b02057403087700000c0600b01ca8c2d00670000300580e0201698c806700000c2a00b08e040208067
  | 7, 7, 0 => 0xc0607d0160388a006700000c0605c0b40900302c700000c0a00b01c16811006700000c0600b3280400302c700000c0601301c0402d012700000c3e81401603808006700000c0608101601c0800670000f40600b01c040d8844700000c0600b08e0381a006700000c060960160400308770000300580e020c7422006700000c0701030609020806700000c3b00b01c04007893700000c0600e0021698e006700000c0612001603800806700000c0631b01c0402d0067
  | 7, 7, 1 => 0xc0600b01c04158006700000c0600e00217803030700000c0280e0021685080670000308080b0201680302c700000c0600b0205d825006700000c0600b01c168ac006700000c0589f08e03808006700000c3b00b01c36c2d00f700000c0604c0160400302c700000c0600b11c24408006700000c0618701c04012006700000c0600b0205080302c700000c0631f0160380800670000300580e0b413422006700000c0580e0bc08820806700000c0600b01c0058f0067
  | 7, 7, 2 => 0x300c00e020168220067000c840600b01c0402d006700000c0600e0f8168030a5700000c0600e02063c12006700000c7907d0160380800670000304800b01c0042d006700000c0600b24e1902f006700000c0600b02012803320700000c0604702012812006700000c0600b1420880302c700015c1e80301802c0085a700000c0600b01c5682d006700000c0580e0121682080670000300580e34404022006700000c0a00b01c040aa806700000c0603f01c0f82d0067
  | 7, 7, 3 => 0xc0100b01c0402d00670000f40180c01637007010700000c0600b0206940302c700000c0584701c08820806700000c070100bc09020806700000c0600b0c00402f00670000f40180c01c1702d024700000c0600b01c00450806700000c0a00e02016812006700000c060920160380800670000f40180c0166500701070000300583c01c0403180670000300580e020c8c2200670000300580e0202a422006700000c0600b02016991006700000c0600b3426800302c7
  | 7, 7, 4 => 0xf40180c01603850822700000c0600b2540402f006700000c060101420900302c7000c940600b01c09c2d006721c00c0600b0021680302c800000c0600b01c7dc2d0a5700000c0606b01601c08006700000c0600b0de0880302c700000c0600501c00431806700000c0604701c00403030700000c0580e020c9020806700000c0601301c04003087700000c0701011e1f02d006700000c060a40160402500670000f40180c09802c0701070000f40180c016038081427
  | 7, 7, 5 => 0xc2380e02009020806700000c4f80e02016803030700000c0600b06c16825006700000c0600b01c18803087700000c0600b0209ac25006700000c0580e11e1902d006700000c060960160402d006700000c0600b01cca02d006700000c0600b01c0403382c700000c0600b01c0043780670000f40180c016038d09a0700000c0632701603808006700000c0580e0205d820806700000c2a00c01623808006700000c2a00c01611c00806700000d9300501c0402d0067
  | 7, 7, 6 => 0xc0607d01c1088480670000000180c0e003808006600000c0600b01c04195006700000c060a201603808006700000c0600b01cca42d006700000cc380b01c04050806700000c060100de0900302c700000c0600b0209bc25006700000c0600b00e0400300f70003240180c01603808006700000c0600b1320f82d00670000300580e0201100308370000300583c0201680302c700000c0600b01c9f42d00670000f40180c016038081a5700000cb880c01601c080067
  | 7, 7, 7 => 0x300580e02029803087700000c0600b01c1002d032700000c0600e1dc1f02d0a5700000c0623103003808006700000d9701401603808006700000c0600b14e04016087700000c5200b01c04020806700000c0600e50016812006700000c3b06101c0402d00f700000c0600b01c04196806700000c0632c01603808006700000c060050021680302c700000c3580501c04050806700000c0632b01603808006700000c0600b020284030d470000f40180c01c040508247
  | 7, 7, 8 => 0xc0600e00217812006700000c0601301c0402d006700000c0607d01608825006700000d4687d01603808006700000c0600b01c3645080670000000180c0160402280660000f40600b0780380805a70000300e00e0201680301a70003d40600b1220402f006700000c0633101603808006700000c0580e020cc020806700000c0600b01ccbc2d00670000304800b01c36c2d006700000c0600b01c04050832700000c0608101c16811030700000c0607d102038080307
  | 7, 7, 9 => 0xc0628a01c0042d006700000c0607d0160381a00670000300580e0201699a33370001d80580e0201682200f70000303e80e02042422006700000c0580e06c16820806700000c0600b01c34008006700000c4d00b01c16811006700000c0580e0209ac20806700000c0600e664090c0806700000c0600b01c2c82d006700000c0600b11c03811006700000c0600b01c08803087700000c4d07d01603808006700000c0600b01c36c50806700000c9000b036038080067
  | 7, 7, 10 => 0xc0589f01c16811006700000c061640160380800670000300580e0fe16822006700000c3e80b13e03808006700000c5b00501c0402f0067000bbc0181401603808006700000c0580e0209bc2080670003880180c01604050806700000c0587102016820806700000c0600b0206382500670000f40180c00a0380085a700000c0617301603808006700000c2a00c01611c080327000030070100f816822006700000c0600b01c04166006700000c0280e0201699a8067
  | 7, 7, 11 => 0xc0605a04412812006700000cb880b01c0f850806700000c0580e02023c50806700000c0600b01c0419b806700000c0604701c00412006700000c0600b17216825006700000c0a00b01c04031806700000c0607d02012812006700000c0601c01c0402d01a70000302700b08e03808006700000c0600b0206040302c700000c0606d0d80400308770000300580e020cd822006700000c0600b01c004bb006700000c0600b01c1882d006700000c0580e0205fc208067
  | 7, 7, 12 => 0xc0603f01c0402f006700000cab01401603808006700000c0600b6760402d006700000c0600e020ce82d006700000c0600b0205c025087700000c0600b01cce42d006700000c0580500e0402d006700000c4d00e02016812006700000c058103061040302c700000c0600b01c1359c006700000c0600b02017c25006700000c062ca01603808006700000c0608e01c0401200670001640181401603808006700000c0600e02009003087700000c0a00b01c040e08067
  | 7, 7, 13 => 0xc0607d01c00403030700000c060a401603800806700000c4f80e02016812006700000c0580e02063420806700000c0632e01603808067700000c0600b01c7b42d006700000c5b00508e0380800670000300580e0202982d006700000c060bc01c0042f006700000c0600b13a04025006700000c3e80b01c08820806700000c061870160400302c70000300580702016822006700000c0600b0201140302c700000c0600e06816812006700000c0600e17e0782d0067
  | 7, 7, 14 => 0xc0607d01649c32006700000c0600b1ae03808006700000c0600b02063c0302c700000c0607d0160380800670000f40180c0163d807010700000c0600b01c0880306770000f40180c0160380818170000f40180c0160402f04a70000300580e02018d9f806700000c060dd01c0042d006700000c058100941040308770000300580e0b816822006700000c0600b01ccf82d006700000c5b09600a0402d006700000c0600b67a1902d00670000300580e6780402d0067
  | 7, 7, 15 => 0xc3e80e0200902080670000f40180c30e02c07010700000c0607d01618008006700000c0600b01c10850806700000c0600b01c00535806700000c060b401603808006700000c058100bc1040302c700000c0a00b0201680302c700000c0603f08e0380800670000000180b01c0402900660000304806101c0402d006700000c0600b01ca502d00670000f40180b01c040c184170000309000b01c04022006700000c0600501c68800806700000c0600b01c168110067
  | 7, 8, 0 => 0xc0580e0205c020887700000c0600b01c5b82d006700000c0634101c0042d006700000c0600e020169a02b4700000c0600b0202841c006700000c0600b01c3b8508a5700000c0600b0200186a320700000c0580e02017c20806700000c0606101c04050806700000c060bc08e03800806700000c0705a04409020806700000c1081401603808006700000c0600b0c01681100670000f40180c4cc02c07010700000c0580e17216820806700000c0600b37a038110067
  | 7, 8, 1 => 0xc0600e02016812006700000c0600b11203808006700000c0600b25416811006700030c0180c0fa0380080670000f40180c0160380818f700000c0589d01c04020806700000c0600b01c0402d343700000c0607d0164a808006700015c1e80c0160402d044700000c0600e0200900306770000f40180c01611c0804a70000000604e01603808006600000c0600b01c040ed006700000c0580e02060da1006700000c0600b01c00537806700000c0600b0e20042d0067
  | 7, 8, 2 => 0x300580e0202842200670000300580e0206c43180670000f40180b01c0402f041700000c058470201040302c70000f4018140160380805a7000d140600b01c0402d00670000300580e0801682200670000300580e0022e82d006700000c0600b1320402f006700000c0600b17e16825006700000c0600b01c6c41100670003040600b01c09c2f006700000c0600b020a3825006700000c061270c816812006700000c0634401c0402d006700000c0580501c040508067
  | 7, 8, 3 => 0x3d40180c01601c08006700000c0600b01cb942d006700000cc580501c0042d00670000f40180c0160405082c700000c058100b412820806700000c2a00b00a11c08006700000c0600b01c7c42d006700000c0600b0201687d82c700000c0a00b24e03808006700000c0634801c0402d006700000c0606002016812006700000c0600b68e03808006700000c063460160380800670003d40600b122040a3006700000c061bd01c0401200670001642c00b01c040508067
  | 7, 8, 4 => 0xd2c0600b01c0402d00670000300580e0201bc2200670006f00180c01604025006700000c0600e0206c41200670003040600b08e03813806700000c0600b0201695202c700000c0600b00212803087700000c0607d0164280800670001500600b08e04022006700000c0612a02016812006700030c0601c01c0402d01a700000c3e80b01c04029006700000c0600b01c041a50067000b2c0180c6920380805a700000c0600b01c0402a806700000c0608101c040318307
  | 7, 8, 5 => 0xc0600b01c0d031806700000c0600b0021780302c700000c0580e020a3820806700000c0600b01c2dc1100670003d40607d01624408006700000c0600b0201683382c700000c4d00b01c04031806700000d4680b01c040e0806700000c0600501c0402d01a700000c0600b69a0380800670000f40180b08e03808041700000c0600b0c608825006700000c0280e020168030eb70000300580e020169a6006700000c0580e1b61680300f700000c0600b00e284110067
  | 7, 8, 6 => 0xc0589f01c04031806700000c0600b01c004b8087700000c0600b0201780782c700000c0600b01c0400334f700000c0600b01c0042f8067000030058100b4111a7006700000c0600b08e03808072700000c0600b00e04020806700000c0607d01c00412006700015c0180c0160402f00670000f40180c0160403782c70000640600b01c0400308770000300580e0bc08822006700000c0580e17e1682080670003d40600b1221681100670000302707d016038080067
  | 7, 8, 7 => 0xb140600b01c0402d006700000c5b00501c16811006700000c060100c612812006700000c5b07d00a03808006700000c0600b13a03800806700000c2c00501c0042d006700000c060810201681802c700000c0600702028412006700000c0580e020b0c2d0067000030ba80b01c0402d00670000300580e01216822006700000c0600b6a203808006700000c0600b5ea0402d006700000c0600b01c5a03180670000300583c01c1fc2d00670000300580e020110033507
  | 7, 8, 8 => 0x300584701c088220067000030070100bc0902200670006f00180b01c0402080670003d4060910201681200670000f40180c0160380085e700000c0600b08e0040302c700000c0600e0b828412006700000c0580e00210403087700000c0600e0202dc12006700000c0600b01cd4c2d006700000c0600b00e04022006700000c0600b01c57003087700000c0635201c0402d00670000f40180c0160394185a700000c0600b00e0dc08006700000ce980b01c284110067
  | 7, 8, 9 => 0xc0600b00e04013806700000c0600b020129ac006700000d0680c016038080067000c4c0601c01c0402d006700000c0600b08e0400782c700000c0580e0c608820806700000c0600b01c169ab806700000c0600b01c79411006700000c0606c020169ab0067000d540600b01c0402d006700000c4d00b0201680302c700015c0180c01611c08006700000c0635401603808006700000c0600b11c0400302c700000c0600b00e04041006700000c0600b020018160877
  | 7, 8, 10 => 0xc060bc0fa03800806700000c0600e00218c03030700015c0180c0160402d02c700000c0600b00216825006700000c0600b01c170e6006700000c0580501c040bb006700000c0600b01c041ad806700000c0603f01c1681100670000000180c01611c0803260000300580e020169ad006700000c0607d07e03808006700000c0602001603808006700000c0606b0160380a806700000c0600b01cd6408006700000c0600b14e03808083700000c0600b0681680302c7
  | 7, 8, 11 => 0xc0600e6c20042d006700000c0600b01c040e080670001642c00b01c040bb006700000c0616f01603808006700000c0600b24e19031806700000ce980e0202841200670000300580e020d802200670000300580e0205d822006700000c0600b02e03808006700000c0600b0204402500670000300580e020d7c22006700000c0635e01c0402d00670000f40181401603808006700000c0600b6ba03808006700000c0600b01c041ae006700000c0589f0201680302c7
  | 7, 8, 12 => 0x180c016038080726000d980180c01601c08006700000c3080e0201680300f70000f40180c0162380701070000640600b01c0402d00670000f40180c0160380808770000302380e0200902200670000f40180c0161681104a7000031b280b01c0402d00670000f40180c01611c07001700000c0600b01c041b2006700000c0600b020d8c0302c700003005b6201c0402d00670000f40180c0fa02c0804a700000c0600b08e03972006700000c0600b00e040320067
  | 7, 8, 13 => 0xc0585a0441040302c70000000603c01c0402d030600000c3e80b0201040302c70000300580e020da42200670000f40180c0160381a05a700000c0600e66416812006700000c2a00b0d00402f006700000c0600b01c0054700670000300580e6d0169b3806700000c070100c609020806700000c0600b0c004031806700000c0600e3ca04012006700000c0a00b01c040fc00670008540180c0160380800670000f40189a0160380805a700000c0600b01c0402f8327
  | 7, 8, 14 => 0xc0600b01cbc00800670000f40180c02016825024700000c0600b01c041b5006700000c0600b01c1786a806700000c0580e00216820806700000c2d80b0f20402d006700000c0600b01c5702d006700000c0600b0200183382c700000c0600b01c024a1006700030c0601c01c0402f006700000c060010b40181802c700000c0600b01c004031b670000305200b01c04022006700000c0600b25404031806700000c0600b01c6d40080670000f40180b13e0380805a7
  | 7, 8, 15 => 0x300580e0209ac22006700000c0600b02016825032700000c0600b13216811006700000c3e81401c04084806700000c0600b01c13403087700000c0607d01626408006700000c060140160381100670006f00180c0160380080670006600600b11203808006700000c0602101603808006700000c0600b01c08902806700000c0580e0204402080670003040607d01603813806700000c0600e0201f0c780670000300583c01c04050806700000c0600b01cdac2d0067
  | 7, 9, 0 => 0xc0606b0160402500670000300587102016822006700000c0600b1b216825006700000c0600b01c041b6806700000c0600501c00450806700000c2d80b01c0402f00670003e80180c0160380805a700000c0600b01c170c0806700000c0636c0160380800670000f40180b01c16811041700000c0805a0481040302c700000c2a00b02e0380800670000300580e06c16822006700000c0600b0ee03808006700000c0600b0201280309370000f40187d016038080417
  | 7, 9, 1 => 0xc0600b01c041b88067000dc00600b01c0402d006700000c0600b08e0386a806700000c060d20160380800670001600580e020168030fb70000f40180c01603808067700000c0600b01c041b7806700000c108140160402d006700000c0600b0200c016087700000c0607d0160380807270006f01e80301802c07022700000c0600b01c0402d36e70000f40180c01c0042d03070000300580e0209bc22006700000c0600b1b616825006700030c0601c08e038080067
  | 7, 9, 2 => 0x3d40600b12204031806700000c0601401c0401200670003040600e04e16812006700000c0622001603808006700000c0600e02081412006700000c0600b01c2fc03093700000c0600b01c43011006700000c0600b01c169ba806700000c0600b01c0402d374700000c0600b0206c40302c700000c0600b01cdcc2d00670000f40180c01649c3205a70000f40180c0160380805a700000c0600b6e40402d006700000c0600b00e03808006700000c0601801c040030877
  | 7, 9, 3 => 0xc2d80b08e03808006700000c0600b01c04173806700000c058100b4104030d470000f40180e0201681204170000f40180c0161800805a700000c0600b3d803808006700000c0600e00218c1200670000f40180c0166f40701070060300580e002168030fb800000dbc00b01c0402d00670001b80600b01c04009087700000c0600201603808006700000c0609902016812006700000c0637701603808006700000c0600b03801c08006700000c06376016038080067
  | 7, 9, 4 => 0xc0600b6f203808006700000c0600b40616825006700000c0607d0160400782c700000c0580e02010403093700000c0580e02016820832700015c0180c0161681100670006f01e80301803808024700000cb880b07c16825006700000c0581011e16825006700000c0607d01c10812006700015c0180c0fa02c0800670000303e80b01c08822006700000c0600b01c68421006700000c0600b01c59c11006700000c0607d0160040302c7000a741e80301802c070107
  | 7, 9, 5 => 0xc3580b01c04020806700000dbd00b01c0402d006700000c0600e02043012006700000c0580e1b21682080670000f40180c016038081b170000300581009411003087700000c0600b01c0418e806700000c0635407e03808006700000c0600b01ccb46a806700000c058100948142080670000f40180c0164a80805a700000c0600b0b40880782c700000c5b00501c04031806700000c0600b01c0402f01a700000c0600b02012803204700000c6300b01c0402d00f7
  | 7, 9, 6 => 0x30058100bc1100302c700000c0580e17e23c2d006700000c0600b70203808006700000c0580501c0402f806700000c0600b0202dc0302c700000c0600e34400403030700000c0600b01c041c0006700000c0637f01603808006700000c0600b01c00488006700000c0600b01c3b82d115700000c0600e020169bf0067000df40180c01603808006700000c0600b020df00302c700000c0600b01c16826806700000c0580e1b616820806700000c0637b01c0042d0067
  | 7, 9, 7 => 0x300705a04409022006700000c0607d0160389f006700000c0600b01c6880800670000300580e17216822006700000c060010b40900302c700000c060d10160385a80670000303e80e0200902200670003880180b02016820806700000c0603f01c04031806700000c0600b01c041c18877000b00018760160380805a700000c0601301c5f82d006700000c0600e02059c1200670000f40180c0fa02c07001700000c0600b01ce082d006700000c3b00c01601c080067
  | 7, 9, 8 => 0x300580e17209c2d00670000f40180c01601c080a1700000c0600b08416825006700000c0600b01c04191806700000c060100b4091c2806700000c0600b0e2040a1006700000c0601801c0402d006700000c060100b40900782c700000c0600b08e0380801a700000c060bc01c0043180670000300580e0205c022087700000c0600b01c1a42d006700000c0600b04a03808006700000c0600b01c0402d384700015c0180c0201681200670000300580e02017c220067
  | 7, 9, 9 => 0xc0600b38011c08006700000c0638801603808006700000c0600e0021686a806700000c0580e0201040320470001b80600b01c0402d012700000c0600b00ee1c08006700000ce980b0202840302c700000c0600b1dc168250a57000e182c00b01c0402d00670000f40180c0160403184a700000c5b0050201680302c700000c0606102016825006700000c2d81301c0402d00670000300589d01c04022006700000c0a00b01c45c08006700000c0600b00e228080067
  | 7, 9, 10 => 0xc0600b01ce2c2d006700000c3b00b01c04007887700000c0608101c1fc2d03070000000601301c0402d012600000c0600b0203a02f00670000f40600b01c0402f0447000030058470201100302c700000dc500501c0402d00670000f47a80c0162440805a700002c0701008211003087721c0302c00b01c0042d006800000c0600e020169c480670000f40180c016038080b7700000c0a00b01c04050806700015c0180c0167c42d006700000c062d701c0402d0307
  | 7, 9, 11 => 0x30058100b412822006700000c0600b01c0042d032700000c0603f0201680302c700000c0638e01c0402d006700000c2a00b0d016811006700000c2d80b01c1882d006700000c0638d01603808006700000c2a07d0161a008006700000c0600b08e0403f006700000c1000b08e03808006700000c0600e0201f003087700000c0600b01c169c6006700000c058100c61040302c700000c0600b00e29c08006700000c0600b002168030d470000f40180c01c0042d0247
  | 7, 9, 12 => 0xc0606b01603800806700030c0607d03803808006700000c0600b72203808006700000c0620901c0402d030700000c060d10160402500670000f4019d3016038080a170000f4018b600a0380805a700000c0600b00212902806700000c0600b020169c802c700000c060bc0021680302c700000c0638f0160380800670001642c00b02016825006700000c0600b01c00403093700000c0600b01c1fc0308770061600280e0200042d00680060300280e04e0042d0068
  | 7, 9, 13 => 0x303a81c01c0402d006700000c0600b00a01c08006700000c0600b0f20402f0067000b800180c01604025006700000c0639301c0402d006700000c0607d0160386a806700000c0600b1320403180670000f40600b08e03808044700000c0580e08416820806700093c0180c0160380800670000000180b00e04020806600000c0606d01601c08006700000c0600b72403808006700030c0601c01c1681100670003040600b01c09c31806700000c0600b01c040030837
  | 7, 9, 14 => 0xc0600b18003808006700000c3eaf801603808006700000c2a0680201681200670003880180c0160042d006700000dcb00b01c0f82d00670000300580e17e16822006700000c0600b01ce542d006700000c0600b01c169ca00670000300580e020a3822006700030c060b403803808006700000c0580e1dc168208a570000f40180b01c0403184170000f40180c016038f2810700000c3080e02016820806700000c0589f01c1fc2d006700000c0280e0021680300f7
  | 7, 9, 15 => 0xc0600b01c041cd00670001b80181401603808006700000c0600b01c17003087700000c2d80b01c16811006700000c0a00b01c0401f006700000c2d87d0160380800670000f40180c1780380085a700000c0600b01c041cc80670003880180c0160402d00f70000300581036212822006700000c0600b7300402d006700000c0600b0201684e02c700000c0600b01c67411006700000c0600b01ce5c00806700000c0600b01c0402d1dd70000f40180c07e0380805a7
  | 7, 10, 0 => 0xe7c0180c016039cf05a700000c060140160400302c70003040600b04e1680302c70000300580e00211003087700000c0600e0201f02d00670000000182001603808006600003005b9d020169ce006700000c3b00b01c0402d00f700000c0600e0b43541200670060302c00b0021680302c800000c0600e5e8168120067000e6c2c00b01c0402d006700000c0600b01c00403204700002c070100b410422006700000c0580e11e0042d006700000c0600e344004120067
  | 7, 10, 1 => 0xc0613a0201680302c700000c058470207e020806700000c0600b01c1fc2d006700000c0600e02067412006700015c0180c0160403180670000f40180b0201682082c70000300580e0c608822006700000c2a00c0160409c806700000c0600b01c2e5d1006700000c0600b00218c0302c700000c062fa01c0402d006700000c0a00b01c0402500670006f00600b01c0402200670000300580e04e169d0806700000c063a001c0402d006700000c6880b01c040208067
  | 7, 10, 2 => 0xc0608101c04050830700000c2a00b02e0402d006700015c1e80301802c08087700000c0600e020169d1806700000c0600b0205082500670006f01e80301802c0802c700000c0600b0205742f006700000c2d80e02016812006700000c0607d0161080302c700000c0605c0b412812006700000c0600b32804025006700000c0600e3ee0042d030700000c0600b02018c0782c700000c060210160402d006700000c3b00b0c00402d00f7000b800180b01c040208067
  | 7, 10, 3 => 0xc060a401c0042d006700000c0600b01c10003087700000c0600b0204300302c700000c0600b01ce9408006700000c0600b01c0400d0b0700000c0600b01c1681101a700000c060960160402f006700000c0607d0160380801a700002c0701036210422006700000c0600b00e040030127000b2c1e8030180380085a700000c0606d0300402d006700000c0580e020169d200670000304800b01c0400308770008542b80301802c08006700000c0604c016040250067
  | 7, 10, 4 => 0xc0581007c1680782c70000300e00e020169d400670000f40180c01603800863700000c0603f01c04054806700000c0606101c0042d006700000c0600b74e03808006700000c060bc01c6880080670000f40180c0162640805a700000c4d00b01c04050806700000c0600b74c0402d02c700000c0600b1420882500670000f40180c02802c0701070000f46080c0160381385a70000000180c01601c0080660000f40180c01603808205700000c0a161016038080067
  | 7, 10, 5 => 0xc0580e020169d500f700000c0600b01c1702d00670000f40180c0fa02c07042700000c0600b01c04018083700000c0600b01c041d4806700000c0600b5b81680302c70000303e80b0201100302c700000c0600b02059c0302c700000c0600b406168030d4700000c0600b02016803088700000c0600b01c0d050806700000c0600b2541fc2d006700000c0600b34268025006700000c0600b01c040030297000030070100c609022006700000c0600b01c041830067
  | 7, 10, 6 => 0xc0609601611c08006700000c0600b01c0889c806700000c0612001603808006700000c0600b020169d702c700000c060a410203808006700000c0a00b01c040d0006700000c1007d01603808006700000c0600b75a03808006700000c6300c0160403780670001640580e020169d6006700000c0589f01c04050806700000c060ab01603808006700000c060130f20402d0067000eac0600b01c09c2d006700000c0600b0206942500670000300585a0441100302c7
  | 7, 10, 7 => 0x601c01c0402d01a60001642c00b01c0042d006700000c0580e02050820806700000c0600b01c169d900670000300581014c3a02d006700000c063b101c0042d006700000c058dc01c04020806700000c060101421281200670000300580e00216822006700000c0705c0b409020806700000c063b00160380800670000f40180c0160380810c700000c0600b01c169d780670000000181401603811006600000c0599401c04020806700000c0600e0201681201a7
  | 7, 10, 8 => 0xf40180c0160042d02c700000c0607d0160407400670000f40607d01603808044700000c0580e11e168030a5700000c2a00b0d00403180670000f40180c0160380816770004880180c01601c08006700000c058100b4105d9806700000c060d101603800806700000c0601301c0402f006700000c0600b0f21882d00670000000180501c0045080660000300580e02044022006700000c060d119c0380800670000f40180c016b640805a700000c2600b01c040208067
  | 7, 10, 9 => 0xc0600e020169da806700000c0600b01ced02d006700000c0600b01c9ec0800670001500c80b0d00402d006700000c0580e34268020806700000c0600b0201145080670000304800b01c0402d00670000300583c020168250067000b800180c01603800806700015c1e80301802c0805a700000d1c80b01c04020806700000c0600b08e004fc006700000c0600b1d01681100670000f40600b01c1681104470000300805a0481100302c700000c0580e142088208067
  | 7, 10, 10 => 0x300580e0026c42200670000000180c01c0782d006600000c0580e0206942080670000000180201603808006600030c0601c01c04031806700000c0600b00e1a008006700000c0600b01c1882f006700000c0600b01c1002d0067000edc0180c0160380805a700000c0580e020169db00670000000181401c04012006600000c4d00b01c0242d006700000c060960d80402d006700000c0600e0204e412006700000c0600b01c02403087700000c0600e002284030307
  | 7, 10, 11 => 0xc0600b01c0418c006700000c0600b01c0400303b700000c0600b08e03859006700000c0600e00216825806700000c060d10163fc08006700000c0600b77603808006700000c0600e044090c0806700000c0600b01c0402d3ba700000c0601308e0380800670000304800b01c041dc806700000c0600b01c18c6a80670000304800b0c00402d006700000c0600500216825006700000c0600b01c60c11006700000c0600e7700042d006700000c0600b24e190508067
  | 7, 10, 12 => 0xc0600b0f216811006700000c0580501c0402d032700000c0607d0161e408006700000c060101d0168120067000030058100b4110030d4700000c0580e020169e000670000f40600e02016812044700000c0600e020169df806700000c0600b01c00516806700000c0600b01c169df006700000c0606101c36c2d006700000c0701014209020806700000c0600b0c0040508067000ef40600b01c0402d006700000c05847020104f7806700000c063bc016038080067
  | 7, 10, 13 => 0xc0600b01c0400312170000300580e02016822032700000c0607d016038ac006700000c0580e02010403245700000c0600b78c0380800670000300580e0202982f006700000c2d80b01c04031806700000c063c501c0402d006700000c2a00c01611c0800670000300580e020111e2006700000c0600b14e0402f02c7000f0c0600e020169e1006700000c0600b01c4ac11006700000c0580501c04003093700000c3e81401603811006700000c0600b01c169e08067
  | 7, 10, 14 => 0x303580b01c04022006700000c0600b1b80380080670000300580e1b216822006700000c0600b3440040302c700000c0607d016038ad006700000c0600b32803800806700002c1e00e02016820806700000c0600e02060c12006700000d4280c0160380800670000300581009481422006700000c0600b78e03808006700000c0603f01c09c2d006700000c3580b00a03808006700000c0600b25404050806700000c0600b08e0383100670000300580e020110030937
  | 7, 10, 15 => 0xc0600b01cf242d006700000c060d10160386c806700000c0580e1dc23c2d0a5700000c0600b0b43540302c700000c0600b0cc01c08006700000c0600b46a03800806700000c2a0fe0160402d00670060300280e0024342d006800000c0604c01603800806700000c0600b7900380800670000300590201c0402d006700000c0600b01c1781100670000300580e1b616822006700000c0600e020424e0806700030c0601c0201680302c700000c0600b01c004a10067
  | 7, 11, 0 => 0xc0a00b01c3fc0800670000300584701c04053006700000c0600b01c0242d00670003880600b0201682200670000f4018540161a00805a700000c0600b01cf282d006700000c0600b01c04003350700000c06096016ce42d006700000c0600e0204ac12006700000c3e81401c04012006700000c060b101603808006700000c0600b020128c0806700000c0607902016812006700000c0a00b01c68408006700000c0280e0021682080670060300580e0021680309c8
  | 7, 11, 1 => 0x5c40580e07c1682200670000f46180c0380380805a700002c0701011e16822006700000c0600b0b457411006700000c0600b01c004d28067006160058050201680302c80000f40180c016038d1001700000c0607d016040ae806700000c0618701604025006700000c0600b01c0403181a700000c0606d0d80402f006700000c060fc01603808006700000c2d80b0201680302c700000c5b00c01601c08006700000c0581030612820806700000c0600b0206740302c7
  | 7, 11, 2 => 0xc0600b01c0d803087700000c0600b02063c25006700000c0600e00228412006700000c060a4016038b4006700000c0601301c1882d00670003040600b01c169e600670003d40600b12204050806700000c0609601616811006700000c060960fa02c08006700000c0600e020f2cc080670000f40180c0160382d0d570000300580e0201100320470000300580e02016883806700000c0600b08e03811006700000c0600e02017812006700000c0600b01c040730067
  | 7, 11, 3 => 0xc058100bc1282080670000f40185b0160380805a700000c4d00b0e20402d006700000c0a00b02016825006700000de800c0160380805a700000c0600b01c041b0006700000c2d80b01c0405f006700000c0600b0e204003087700000c0600b01c041af806700000c0600b020c100302c700000c0600b01c169e7bce700000c0600b13209c2d006700000c2c0140160380800670000f40180c0160380819d70000300580e020f342d0067000030058100c61100302c7
  | 7, 11, 4 => 0xc0604701c04012006700000c5b00501c040508067000031ec00e020169eb806700000c0600b01c040033d6700000c060100b45741200670000f40180c016038083d5700000c063d401603808006700000c0600b00e3b808006700000c058f601c04020806700000c0602102802c08006700000c0600b7a603808006700000c0600b7a403808006700000c0600b01c98c2d006700000c0600b01cf4408006700000c0600b00e1b008006700000c0580e020604208067
  | 7, 11, 5 => 0x3040600b01c2982d006700000c4b00b00a04050806700000c0600e020f7412006700000c0609602016812006700000c0600b01c041ee00670003040181401603808006700000c0600b0201680d02c700000ded80501c0402d00670000f40180c016038083da700000c0600b01ccb41100670000300583c01c0042d006700000c0600b01c169ec80670000000180b00a01c08006600000c0580e02060c50806700000c0616101603808006700000c0600b01c0059c0067
  | 7, 11, 6 => 0xc0600b01c041f0806700000c0600501c16826806700000c0607d02603808006700000c0600b00e0400303070000300580e1dc168220a5700000c0600b0203a03180670000f40600b01c0403184470000303080e0201682200670000300580e020169f0006700000c2a0180d00402d006700000c0600b0201293b006700000c05bdf02016820806700000c0600b7bc0380808370000300580e08416822006700000cc380b01c0402080670000000600b00e040220066
  | 7, 11, 7 => 0xc0600b0204e40302c700000c0280e0d8040508067000f99f280c0160380805a700000c0600b01c041f2006700000c0600b01c0419800670001600580e020169f1806700000c060bc01c00450806700000c0580e02063c20806700000c0600b02016803029700000c0600b01c041f1006700000c0584702012820806700000c0601301c16811006700000c0603f01c04050806700000c060a401603808006700000c0600b01c6d011006700000c060d1016038210067
  | 7, 11, 8 => 0xa800180c0160402d006700000c0600b01c0402d3ec700000c0600b01c0d82d006700000c0600b01c04135806700000df580c01603808006700000c0600b01cfa82d006700000c0607d01603831006700000c0580e020169523e970000f40180c0160405084a700000c063e801603808006700000c2c00b0201680782c700000c0600b00e04000806700000c0600b01c1fcb38067000000018140160400302c600000c0600b7ce03808006700000c0600b01c005290067
  | 7, 11, 9 => 0x30058470207e022006700030c0180c01601c08006700000c0280e0202840303070000f40600b0201682202c700000ce981401603808006700000c0600b01c04137806700000c0600e04409003087700000c058101421040302c700000c0600b01c2e403087700000c0580e4e616820806700000c0600e020169f7006700000c0600e0206d01200670000306880b01c04022006700000c0600b01c51811006700000c0600b0f204031806700000c0600b7da038080067
  | 7, 11, 10 => 0xb800600b01c0402200670006f00180c016038080877
  | 8, 0, 0 => 0x180c0fa02c0702200ce0000180c0160380805a4d401a0000030ec0300580e02001843c0000060300580e0b46801100680003040180c0160380805e00d00000180c0fa02c0701034001a00000301802c070107e01680340000060300580e6d00402d006800000c0580e02060c2d04100d00000180c0163d8070100b401a00000301802c070100b4cd003400001802c0701000216822006800000c0600b0201682f04a00d000001bef01802c070100b401a0000030181600580e020178034000006030070100b4128120068
  | 8, 0, 1 => 0xc0580e0201682f04100d00000180c01c0402d1a004801a000000006030058100bc01816380018200c0600b08e03808006800000c0600b01c041f986300d00000180c016070070100b401a00000301802c07010080168034000006030058470201682500680000000180c0160402500610ee0000185401802c070010b401a0000030181600584701c0400340000b200c0600b01c04050806800030c0600b01c0402d04400d00000180c016fc80805a00c0b200000301802c070100b4019f8c000006030c380b01c0402d0068
  | 8, 0, 2 => 0xc0600b01cfd40805a00d00000180c0160380805a78401a00000301802c1e00e02016803400000000c0600b13a03808006700000ce980c0160380805e00d00000180c0160380805a6ce01a00000301802c0805a1420181640000060314480b01c1681100680000000180c0160380817010ee0000180c016039fa0100b401a00000301802c0701037e16803400000000c0600b01c0402f80670000000180c01c1681102400ce0000000301802c070b90b4019c0000301802c5380e02001843c00000000c0607d01c040120067
  | 8, 0, 3 => 0x1b80180c0160380806300d00000180c0160140701000c21e00019801802c070100b41100340000065c40600b01c0f82d006800000c0600b01c0404785a00d00000180b08e0380805a08201a0000030ec0300580e0201680340000060300580e0200f83180680000001e80301802c070100bce0000000301802c2381000c0b1c0000000602c0701008201843b8000060300580e02017811006800000c0600b01cfdc0805a00d00000180c0da02c0701000c21e00000c0160380805a04811003400000603005bf601c0402d0068
  | 8, 0, 4 => 0xc0600b01c040d605a00d00000180c0fa02c071a102001a00000301802c073870201680340000060300580e02018c25006800000ce980c01611c0701000d00006180301802c0701028401a00003d0060300580e02016850c0000060300580701c04050806800000c063f80160380805a00d00000000301802c0805a094019c000030ec030058600201680340000060300580e0200242d00680000300580e0201682200614b00000185401802c070100b40ca00000301802c0806f0b401816400000602c070100b4105308068
  | 8, 0, 5 => 0xfe80180c0160380805a00d00000180c016038081700bc01a00000301802c0803e0b401816400000000c0600b01c2fc2d006700000c0600b01c0042d05e00d00000180c0160380839e0b401a0000000060300580e020a380338000060300580e7f204031806800000c0580e02016820b4200d00000180c01629c070100b401a00000301802c070100b4bd80340000060303e80b01c3fc0800680000001e80301802c2380e020e0000180c01611c0701004401a00000301802c071a10b40880340000060300592701c040508068
  | 8, 0, 6 => 0xc0600b00a0380805a00d00000180c10202c070100bc01a0000030181603e80b01c0400340000060300580e0200180908780000000180b01c0402d04100ce00001bfc01802c070100b401a00000301802c0705a79e0880340000060303680b01c0402d006800000c0600e3420402d02400d00000180c016fec070100b401a00039f0060300580e0201680340000060300580e0204342d006800030c0600b0380380805a00d00000180c0160380805a75401a00000c17802c070100b41100340000dc00c0600b0201680302c8
  | 8, 0, 7 => 0x300580e1220402d04400d00000000301802c07063044019c0003d0dc00c0600b01c0402d40000b20302c00b01c0402d006800000c0600b01c0402d25d00d00000180c01611c070102e001a00006e0060300580e0202f80340000060300588e01c0402d00680000f40180c0160380803e0b500000180c016040b805a2ba01a00000037800c0600b01c0400338000060300584701c0042d006800000c0607d0160402d04a00d00000000301802c0700100c21dc000030182900580e02018c0340000060302c00b01c168110068
  | 8, 0, 8 => 0xc0600b01c3b80818f00d00000187d0160380805a08201a0000000060303e80b020018163800006030058100b46800302c80000f40180c016038080a100d00000000301803808063048019c000030160380805a0820181640000060300580e020168030fb800000c0600b01c0401b05a00d00000180c0b00380805a04801a0000030182040584701c04003400007a00c0600b01c0402d04a800000c0600b01c0402d0064ab00006080301802c0705a04401a00000301802c070100b4c0403400018200c0607d016038080068
  | 8, 0, 9 => 0xce980c0160382d02200d0000019d30181f40580e02001a0000032e20300580e02017803400000000c0600b01c0042d006700000c062650160380805a00d00000180c0160383401000c21e00000301802c070100b401833c0000a80300580e02016822006800000c0600b01c0402d00602500000180b3e00380805a08201a00000301802c070100b4cfc0340000061500580501c0402d006800000c0600b3860380805a00d00000180c0160380805a54801a0000000060300585a04401816380018200c0600e020168120068
  | 8, 0, 10 => 0xc0600b6920380805a00d00000180c0160380805a7fc01a0000032e20300584701c0400340000060300580e34204031806800000c0608101c0402d00606100000180c0160380805a6ac01a00000007a00c0600b01c16811380000000c060100b40900302c700000c0600b01c0402f00640900000180c0166f4070100b401a00000007a00c0607d0160380838000060303e80b01c0401100680000f40180c0160380805a34100000180c016ff4070100b401a00000301802c070100bc01807c00000000c0600b01c040880067
  | 8, 0, 11 => 0xc0600b01c5c02d02200d00000000301802c070100b40c9c000030181f40580e0205c00340000060303e80b01c0042d006800000c0600b01c0402d00f0590001c300301802c070100b401a00000301802c070100b4b4003400000000c0600b020168030d4700015c0180c0160380805a00d00000003d006030070100b4091c000030180380805a0440900340000060300580e0021680302c800000c0600b01c2e40805a00d00000180c01611c0701000c03e00000301802c0701036216803400000674c0600e020168120068
  | 8, 0, 12 => 0xc0600b01c0402d01206100000180c0fa2040580e02001a000059006030058100b4128034000006030058100b418c2500680000000180c0160386d85a00ce000018b601802c070340b401a00000301802c070100b4d0003400000000c0606b01603808006700000c0600b3420402d00605900000000301802c070d90b4019c000030181600580e02018c034000006a680600b01c16811006800000c0600b01c0401218100d00000000301802c0804a40a019c0000316c0300580e02001843c00000000c0600b01c040030937
  | 8, 0, 13 => 0xc0600b01c0f83205a00d00000180c0b002c0805a00c0b20000000060300580e02001902380000000cb880b01c0f82d00670000000180b01c0404785a00ce0001e80301802c071a102016a00000301802c070ee02001843c0000060300580e0d804003087800000d5600c0160380805a00d00000180c01c040b805a04801a00000301802c070107fe16803400007a00df280c0160380805a80003040180c0160380806300d0000000e2006030058100b4019c0000c0160380805a0bc1100340000060304080b01c168110068
  | 8, 0, 14 => 0x300580e0201682231600d00000180c1a202c2380e02001a00000301802c0740202016803400073600c0600b01c0402d00680001640180b01c0402d04100d00000180c0160380800606021e0000038020300580e02016803400000602c070100b418c20806800000c0600b01c7940805a00d00000000301802c0806300c0b1c0000351402c070100b410403400001802c2380e0201682200680000000600b01c0402200610ee0000180c1020380805a04801a00000301802c070bf02016803400000603005c0001c0402d0068
  | 8, 0, 15 => 0xc0600b01c0403182200d00000180c0160380818308201a0000032e20303e80b01c04003400000000c0600b01c1082d00670000000000301802c0381000cc0000180c0160380800100c21e00003d0060302c00b01c0402d400000674c0600b01c04031806800000c062910160380805a00d000001a9201802c070100b401a00000301802c070100b401947c0005bc0f40180c0160380805a800000c0600b01c0402d3a100d00006080301802c0805a00c0b20000038060300580e0201680340000062d80600b01c0402d0068
  | 8, 1, 0 => 0xeac0180c0160380805a00d00000000c0160380805a088019c000c30062680580e02016803400018600c0600b01c04003087800000c0600b01c3b80805a00d00007a80301802c070100bc01a00003d18200c0600b01c0402d40000060300580e0b40880300f800000c0600b24e0402d04a00d00000180c0160380805e80801a0000030181f40580e02001807c0007cc00c0600b01c0402d00680000000180c0160387705a14ae0000003d0060300580e02018dc000000060303080e0201680338000065c40600b01c168110068
  | 8, 1, 1 => 0x1e80301802c0805a058e0000180c0160380085a0c601a00000301802c0805a0440181640000dc00c0600b01c04050806800000c0600e0201681200601f00000180c01672c070010b401a00000301802c070100bc10403400000000c060d101603808006700000c0600b01c0401f0a100d00000180c02802c070100b401a00000301802c070100b40181840000060300580e80a0402d006800000cb880c01c0402d02400d00000180c01604c070100b401a0000033a6030058100b40181640000001642c00b01c0402d0067
  | 8, 1, 2 => 0xf4019d301802c070100b500000180c0160380805e08801a0000f5006030058910201680340000000300580e0206c422006700000c0600b01c0405084a00d00000180c016038080010b401a00000301649c070100b41040340003780f40180c0160380805a800000c3b00c0160380819d00d00000180c0fa02c070420b401a00003d0060315680b01c0402d4000000b800180c0160380800670000000180c01611c081f800ce0000180c016038081700c601a0000590060300580e0021680340001ea00c0600b08e038080068
  | 8, 1, 3 => 0xc0600b0205c02d00605900000180c0160380805a0fc01a00000301802c070104901680340000181f40580e02016822006800000c0600b01c040030a510f00000180c0160380805a72001a0000c30060300580e0201680340000060300580e02009c2f00680000300580e0201682200605900001e80301802c070100b408a0001980060300580e02001843c00007a00c0600b01c7ec0805a800000c0600b08e0380804100d00000180c016700070100b401a0000030182040580e02018c0340000060300580e020090030878
  | 8, 1, 4 => 0xc062690160380805a00d00000180c10202c0805a00c0b200000301802c070100b40184e40000060300584701c0401380680000000180c09802c0701000ce0000000301802c07010284019c00000006030058dc01c04003380000000c0600e0b816812006700000c0600b01c0402d16a00d00000600b01c0402d0444a001a0000000060300599401c0400338000060320300b01c0402d006800000c0600b08e0380804400d00000180c016038080640bc01a0000030183443e80b01c04003400007a00c0600b020168250068
  | 8, 1, 5 => 0xcb880c0160380806300d0000cc00301802c070100b401a0000000060300580e0206940338000060300580e02036c2d006800000c0600b01c0402d02400d00000180c016038080d90b401a0000f50060300580e0205180340000060300592701c0042d006800000c0606d0161b00805a00d00000000301802c071a1340019c0000301802c070100b502003400007a00c0600b01c040b805a800000c0600b08e0380815f00d00000000301802c070a1044019c0000380e0300580e0201680340000060305e00b01c040030878
  | 8, 1, 6 => 0x3d40180c0fa02c0701000d00000180c0fa1300580e02001a00040a0060300580e02016803400000602c070100b47e020806800000c0600b01c1681129900d0000de03d0060300580e02001a00000301802c0709102001843c0000060320480b01c0402d00680000000180c01c0405082400ce0000180c13402c070100b401a00010e0060300580e0021680340000060300580e02018c0300f800000c0600b01c0402d00614b00001e8030182040580e02016a00000301802c070100b40195a400007a00c0580e020168208068
  | 8, 1, 7 => 0x180c00a0380085a00ce0000197101802c0805a00c0b20000030182f00580e020168034000006030e880b01c0402d006800000c0600b0380380805e00d00000180c01603a060100b401a00000301802c071a200216803400000602c0701007c1680300f800102c0180c0160380805a00d00000000c0160f0070100b4019c0000301802c073a602016803400018200c0600b01c09c2d00680003d40180c0160382d02200d00000180c01627c070100b401a00000301802c070100b4ab80340000065c40580e0200f82d0068
  | 8, 1, 8 => 0xd7f00c0160380805a00d00000180c016038080420b401a00040f0060300580e0201680340000060300580e0210382d006800000c0600b03811c0701000d00000180c12c02c070100b401a00000301802def00e0201680340000060300580e34204050806800000c2a00c0160380800610f00007a8030180380805a04801a00000301802e0680e0201680340000062d80600b01c04086006800000c0600b01c1681104100d00000180c0160380805a00ceba0000030181f40580e020104034000006030058100b40180782c8
  | 8, 1, 9 => 0xc0600b01c09c2d02200d00000180c0160380085a3f001a0000030181f40580e02009c0340000b20300580e02016822006800000c0600e0201681204100d00000600b01c0402d06308801a0002cb0060300580e02016803400007a00c0600b01c0402d00f800000c3b00c0160380805e00d00000180c0160382d02208801a0000030181f40580e0201100340000060300580e020169f1806800000c0600b01c3b80805a14b00001e80301802c070010b401a00003d0065c40600b01c0402d4000006030058100b412a080068
  | 8, 1, 10 => 0xc0600e02009c2d02400d00000180b01c0402d0413de01a00000301802cdc80e020168034000006030058a701c0402f00680000000180c30e02c0701000ce0000187601802c2380e02001a00000301802c0805a142128034000006030070100b409022006800000c0600b01c1902d02200d00000180c0fa02c070100c801a0000030181600580e02028403400000000c0580e02060c20806700000c062d40160380805a00d00000000301802c7b00e020019c000000060300580e02060403380000000c0600b020178250067
  | 8, 1, 11 => 0x104c0180c0160380805a00d00000180c01611c5380e02001a00000301802c0280e020178034000006030070100c81681200680000000180b01c0402f04100ce0000180c0da02c070100bc01a0000000060500580e02016803380082400c0600b01c0402d006800000cb880c016038080a900d00000180c0160380805a27201a0000000060300580e02063c0338000061500600b01c0402d006800000c0600b8220380805a00d00000000301802c23810094019c00003018070070100b401818400018200c0600b01c040508068
  | 8, 1, 12 => 0xce980c016038080a100d00000180c0160142380e02001a00000316c0300280e02016803400000000c0584701c04020806700000c0606d01611c0701000d00003700301802c0805a09401a0000030180382e0100b409003400001802c9380e02016822006800000c0600b0200f82d04a00d00000180c10202c0707f0b401a0000c30060300e00e0201680340001ea00c0600b01c04031806800000c0580e3920402d04100d00000180c016b5c070100b401a0000030160380805a14210403400000000c0600b0202840302c7
  | 8, 1, 13 => 0xc060580160380817600d00000180c16802c0e00e02001a0000030fa0500580e0201680340000060300580e342040d000680001640180c016038081a500d00000180c016824070100b401a00000301802c070100c61040340000000f40180c016038080a1700000c0600b0380382d02200d00000180c016038080a104401a0000030181f40581c01c0400340000060304b00b00a0402d006800000c0600b08e0380800610f00000180c01c0402d02430201a000000006030058100de0181638000060300580e02060c2d0068
  | 8, 1, 14 => 0xcb880c0160381385a00d0000018760181f40580e02001a00000301802c0701004e18c03400082a00c0600b0201680302c800000c0601c01c0402d02400d0000370030160380805a08201a0000030160380803e0b41040340000060300580e02018c2200680000000180c0160380085e00ce0000180c00a038360100b401a0000f5006030058100b40181640000060300580e02017803012800000c0600b01c6fc2d02200d00000180c01611c0701021201a0000030190500580e0201680340000060300580e0201680301a8
  | 8, 1, 15 => 0xc0600b01c0403206300d00000000301802c2380e002019c000000060303e80b020128033800006030058100b468025006800000c2a00c0da02c0805a00d00001e8f50060300580e02016a0000030b002c070100b401807c0000060300584701c04003012800000c0580e0201682504100d00000180c016060070100b401a000003018014070100b40181840000060300580e0205c05080680000000180c1020380805a060e0000180c0160402d04100c0b20000030ec0300580e0b40880340000060300580e002168508068
  | 8, 2, 0 => 0xc0600b01c0402d23a00d00000180c0160402d04400c0b20000030182040580e02028403400000000c0600b01c0d02d00670000f40600b01c0402d04400d00000180c00a038080010b401a00000301802c070100b4a300340000060300580e02016930806800000c0600e020168123c200d000001c1601802c070100b401a00000301802c071f700216803400000000c4d00b01c0402d006700000c0600b08e0380805a00d00000000301802c4700e020019c000000060300580e02001843b80000000c0600b0b4088250067
  | 8, 2, 1 => 0x10640180c0160380805a00d00004680301802c070100b401a0000000060300805a0940900338000060300580e0d00402f006800030c0180c00a0380805a00d00000180c017060070100b401a00000c0160380805a3f01100340000060300581004e1680302c800000c063260160380805a00d00020b80301802c070100b401a00000000602c4f80e020168033800006030058a701c1681100680000f40180c0160380805a08300000180c0fa02c5380e02001a0000030ec030070100b40900340002e800c0600b01c0402d0068
  | 8, 2, 2 => 0xc060a701c0402d02400d00000180c0160140705a04401a0000030181f40580501c0400340004e400c0600b01c0402d006800000c0600b01c0400302c10f0000000030160382d022082019c000030181b40580e0b40880340000060300580e8340402d00680000000187d0160380804100ce0003700301802c070010b401a00000301802c070740201680340000060303687d0160380800680000f40180c0160380805a08900000180b01c0402d1a008201a00000318c030058100b40181640000060300580e07c0042d0068
  | 8, 2, 3 => 0xc6680c0160380805a00d00000000301802cde80e020019c000030181f40580e020424034000006030058ee0203a02d00680000f40180c016038080640b50000019d401802c070100b401a000000006030059270c81680338000060318580b01c0402d00680000000180c0160380805a00ce0000180c0160380085a09401a0000000060300580e02001833b8000060300580e0b408803087800000c0606b016038080a100d0000000030180380085a00c0c1c0003d0060300580e02009c2d40000060303e80b01c040030878
  | 8, 2, 4 => 0x180c0164a80805a00ce0000180c016038080060242620000030180380805a04801843c0000060300580e0202840300f800000c0600b01c0402d33500d00006180301802c070100b406a00000301802cd08100b412803400001802c070100b411003333800000c0600501c0402d02400d00000197101802c0701014201a00000301802c070100f816803400000000c070100b40902080670000000180c0161800805a00ce0000180c016070070100c601a00000301802c0705a2120880340000060303680e020168120068
  | 8, 2, 5 => 0xc0600b0380402d006059000001c1d01802c070100b401a0000030181f40580e02016803400000000c0607d01603800806700000c0607d016038080060cf00000180c0160380085a34001a0000030160380805a0824b80340000060300580e0b408803012800000c0600b020168250061a900000180c01c0402d10904801a0000030181f40580e0200180940000070700600b01c0402d006800000c0600b01c0402d18400d00020d80301802c0701000c21e0000000060300580e0206c40338000062d80600b01c0402f0068
  | 8, 2, 6 => 0xc061c301c0402d02400d00000180c0160380805a63801a000000006030058100c61280338000060300580e02016928006800000c0600b83c0380805a00d00000180b01c6840805a08201a00000301802c070ee02017803400000000c0600b00e04050806700000c060b40160380805a00d00000180c0160381f05a00c2960000030a8030058680201680340000060300580e0d80402f006800000c5b00c01611c0701000d00000180c0167c0070100b401a000003018160058100b41280340000061d80600b01c040318068
  | 8, 2, 7 => 0xc3b00c0160402d00605900020d80301802c070100b401a00000301802c07001394168034000006030058a701c04031806800000c0600b01c0402f00606100000180b00a0380805a14201a00000301802c4480e02016803400007a00c0600b0380380805a80000000180c01c0042d02400ce0000000c0160380805e088019c000c1006030058100b412803400062600c0600b01c0402d00680000007a80c0162440805a00ce0000180c0160380805a00d07e0000000060300580e0202dc033800006030070100b4090030128
  | 8, 2, 8 => 0xc0600b08e0380800606100000000301603808063082019c000000060300580e3ca0400338000060303680b01c04031806800000c0600b01c1a02d02200d00000180c0fa02c0706802001a00000001802c2380e0201100338000060300580e0200042f006800000c0605b0160380805a00d0000018580160380805a08201a00000000674c0580e0202840338000060300580e0b4089680068000000018b600a0380805a00ce0000180c01611c070ee02001a00000301867c0580e02016803400001802c070100b4284220068
  | 8, 2, 9 => 0xc0600b01c6840085a00d00000180c0160380805a79801a0000033160300580e00216803400000000c060bc01c0042d006700000ce980c0160402d04a00d00000180c01629c0805a00c0b20000590060300580e02001843c0000060300580e0210842d006800030c0180c0160380805e00d00000180c016238070100c601a00003d0061d80600b01c0402d4000006030058100b412a1000680003040180b01c0402d04100d0000000030180fc070100b4019c0000301802c070104b01680340000060300580501c040318068
  | 8, 2, 10 => 0xc0606d0160402d00605900003700c0160380805a08801a0000030180380805a68009003400018200c0600b01c3b82d00680006240180c0160380805a00d00000600b01c0401f05a08801a00000301802c070100681680340000060300580e002168031f6800000c0600b01c0402d0061d700000180c01c1a00805a04801a00000007a00c0600b0201682538000060319700b01c0402d006800000c0600b0201681104a00d00000180c01611c0701000201a00000301802c070100b4019e7400000603005a4001c0402d0068
  | 8, 2, 11 => 0xc0600b01c040318060250000018b60181f40580e02001a0000033a602c070100b41040340005de00c0600b01c0402d006800000c060580160380085a00d00007a80301802c0701014201a00000c0160380805a094110034000006030058100b401816087800000c0600b01c0405305a00d00001e80301802c0701073c16a00000301802c070100b4eb003400007a00c0600b14e0380805a800000c0600b00a0402d00605900000180c016038138640b401a0000c30060300584701c04003400000000c058100b41040302c7
  | 8, 2, 12 => 0x1e8030160380805a082e0000180c01672c070100b401a00003d0060303680b01c0402d4000006030058100b44240302c800000c0580e0201681104100d00000000301802c070010c6019c001980060300580e020178034000006030058102e01682500680000000180c0162640805a00ce00001a920181f40580e02001a00039f07a00c0600b01c0402d400000000c060140160380800670000006080c0160381385a00ce0000180c0160380805e04801a0000000060300580e0208140338000062d80600b01c168110068
  | 8, 2, 13 => 0xc060810160402d04a00d00000180c01649c080640b401a00003d0060300580e02016843c0000060300580e020284208068000000de03d0060300580e020e0000600b01c3b8080a60b401a0000000060303e80b01c108033800006030070100021680303080003040180c0160380085a00d00000180c0160380805e00c2960000030190880580e0201680340000b200c0600b01c0402d00680000f40180c016014070100b500000180c0160380805a38201a00000301802c0b80e0201680340000060314500b01c0402d0068
  | 8, 2, 14 => 0xc0600b01c0405084400d0000063d80160380805a08801a00000301802c0805a00c04816400007a00c0600b01c0402d10980010940180c0160380805a00d0000cc00301802c2380e02001a00000301802c070ee0b40880340000060300580e0d816811006800000c0607d0160387701000d00000180c01611c0701004801a00000301802e1200e0201680340000062d80600e02016812006800000c0600b01d08c0805a00d00000180c01649c0701000c21e0000000060300580e0204300338000060303e80b01c1b0080068
  | 8, 2, 15 => 0xc0600b01c040138a100d00000180c0fa0500580e02001a000000006030058100b403c1638000060303e80b01c04003030800000c0580e020168209c800d00000180b01c040b805a08201a0000000ae00c0600b0201680338000000300580e0b408822006700000c0600b01c040410a100d000001c2601802c070100b401a0000030182f00580e02017803400000000c0600b0021680302c700000c0600b08e0380800614b00000000c0fa02c07010088019c000000060300580e02059c03380001802c070100b4680220068
  | 8, 3, 0 => 0xd980180c016038080a100d00000000c01c0402d024088019c000030182f00584701c0400340000000f40180c0160380085a700000c0600b01c0042d02200d00000180c0fa02c0701000201a00000301802c070100c82840340000062040580e0201682080680000f40180c0160380805a02500000180c016038340100c601a0000033a60300580e002168034000006030070ee02016812006800000c0600e0d80402d02400d00000180c0160380085a3d201a00000301802c6e80e0201680340000060300580e0b4088030308
  | 8, 3, 1 => 0x4380180c0160380805a00d00000180c01c0400085a04801a0004280060300580e0201680340000060300580e02016971806800000c0600b0201682500601f00000180c0ea02c070100b401a00000301802def04701c04003400000709c0600b01c0402d006800030c0180c0160382d02200d00000197101802c0805a09401a0000c30060303e80b01c0400340000060300592701c0402d006800000c0600e0201681200606100000180c68202c070100b401a00000301802c070910201780340000060300580701c0402d0068
  | 8, 3, 2 => 0xc0600b01c6880805a00d0000000c3018070070100b4019c0000c016038d08100b41100340000062d80600b01c0403180680000000180c016038d100100ce0000185401802c070100bc01a0000030183f80580e02016803400018600c0600e02016812006800000c0600b01c2fc2d00601f00002b83d0060300580e02016a0000030189a43e80b01c0400340000060300580e0025c02d006800000ccb00c0160380805a00d0000000030a802c340100b4019c0003d00603005b4901c0402d400007a00c0600b01c040030878
  | 8, 3, 3 => 0xe1500c0160380805a00d00000180c016194070100b401a0000000060300580e02067403380033000c0607d01603808006800000c0600b37211c0701000d00000180c0160700701014201a00000301802c0705a04409003400000602c070100b41040300f800000c0607d0160380802400d00000181901802c070100b401a0000030182040580e0021680340000060321480b01c0402d006800000cb880b01c0402d04100d00007a80301802c070360b401a0000000060300580e0b435403380007a00c0600b01c1a00805a8
  | 8, 3, 4 => 0xf40180c0160380805a00d00000180c0160380805a75001a00000316c030058100b40181640000181600580e02016822006800000c0600b08e0380813900d00000180c0160380805a44801a0000032e20300580e1dc1680340000060300580e1dc04031806800000c0600b01c1b00806300d00000180c0160382d02200c2960000030b002c0280e0201680340000061500600b08e03808006800000c0607d0160380800614b0000000030b602c070100b4019c000030182f00701000216803400033000c0600b01c168110068
  | 8, 3, 5 => 0xc0600e0201681200614b00000180c1781f40580e02001a00000372c0300580e0201680340000061d80600b01c0405080680003040600b01c0402d04400d00000180c0160380805a00c20e0000030180380805a0480195a40000060300580e02018c0303080006600180c01c0402d02400d000001b8a01802c070100b401a00000001802c070100c61100338000ec0304800b01c0402d00680060302c00b01c0402d00606120000185401802c488100b401a00000301802c0705a0446f803400085600c0600b01c0402d0068
  | 8, 3, 6 => 0xc0600b01c0402d42e00d00000180c0160380085a00c03e00000301802c0701085a1680340000060300580e020f2c2d006800000c0600b01ce1c080a100d000001c2c01802c0701000c21e0000032e20300580e0021680340000060300580e02000431806800000c0600b1dc0402d00605900000000301802c080a1094019c0003d0062d80600b01c0402d40001820300580e02009c2d00680000000180c0160380805a034e0000180c016039b08100b401a00180c0b002c070100021680348000060305e00b01c168110068
  | 8, 3, 7 => 0xf40180c016038770100b500001e80301802c0706c02016a00000000000c0a00b01c04003300000000c0600b01c0409c8067000f981e80301802c070100b500000180c0160402d0060600b200042f0060300580e02016803400018600c0600b01c04031806800000c0600b01c2442d02200d00000180c0fa02c0709102001a0000030182f0070100b4090034000006030058a701c04050806800000c061200160380800610f00000000c0160402d04400c0b1c003c30060300580e0201680340000060303e80b01c040210068
  | 8, 3, 8 => 0xc0600e1220402d02400d00021900301802c070100b401a00000301802e1880e0201680340000060300580501c0405080680003d40180c0160402d04a00d00000000301802c080e80b4019c0000007a0300580e0201682238000060321800b01c0402d00680000000180b01c0405084100ce0000600b01c0402d02208801a0000030181b40580e020284034000006030058100021680302c800000c0600b08e0380805e00d00000180c0160380805a00ccce00006e01802c070100b40180940003a60300580e020168220068
  | 8, 3, 9 => 0xc0600b01c0403182400d00001e80301802c0701000216a0002d10060300580e02016803400001802c070100b4111ce00680001b80180c0160380805a02500000180c0160380800601e24e00000301802c0805a0941040340000061500600b01c1681100680000000180c01c0401218100ce000018540181f40580e02001a0000038580300580e02016803400000602c070100b4104033e980000000180c0160380818300ce0006180301802c0805a00c0b200000301802c0701086616803400007a00c0600b01c0402d0308
  | 8, 3, 10 => 0x180c0160380805e00ce0000180c6f602c070100b401a00000301802c0805a094110034000006030058ce01c0402d00680000f46180301802c070100b500007a8030160380805a08201a00000301802c070100c601852c00001802c070102e016822006800000c0600b01c0402d41000d00000000301802c07010256019c0000301802c070100b4019c1c00000000c3e8140160380800670000000180c0161e40805a00ce0000180c24002c070100b401a0001980060300580e02018c0340000060300580e7e40402d0068
  | 8, 3, 11 => 0xc0600b01c6880800100d00000180c016038e48100b401a00000301802d1100e0201680340000060305e00b01c0403180680006600180c0160402d006059000001c3401802c070100b401a00006e0060300580e02001843c000006030058100b40900302c80000000180c016038008a100ce000018760160380805a00c03e00000301802c070010b41340340000060300580e0200f80308780000304080b01c0402d04400d00000180c0160401385a09401a00000301802c070101420180940000061500600e020168120068
  | 8, 3, 12 => 0x3005b9d01c0402d04400d00001e9980060300580e02016a00000301802c070100bc01816400007a00c0600b01c0402d024800000c0600b01c0403785a00d00000180b01c0402d04108801a0000000060304b00b0201680338000061500600b08e0402d006800000c0600b01c0402d3f300d00000180c016038081f70b401a00000301802c070100b435403400000000c0600b08e03808006700000c064090160402d00605900000180c0160380804a00c21e000000006030058100b4574033800006030058100b4018160a58
  | 8, 3, 13 => 0xc0600b01c0402d00686b00003700301802c070100b401a00000301802c070680202840340000060300580e0200f82d006800000c0580e0201902d04100d0001310030160380805a08201a0000f50060300580e0021680340000060305e00b0201680302c80000f40180c0160380805a14b00001e80301802c070100b482e0000034bc0300580e02016803400301802c0280e02009c2d006900000c0600b01c1682f02200d00000180c0fa02c070100bc01a00000301802c0709102018c03400000602c0701004e168208068
  | 8, 3, 14 => 0xc0600b08e0382d02200d000001c3901802c070100b401a0000030180380805a0bc0900340000060300580e0021682080680000000180c0160381100610ee0000180c0fa02c2380e02001a00000301802c070100b486003400001802c070100b41100300f80000000180c0260380805a00ce0000180c0170e0070100b401a0000000060300580e0206d00338000060300580e02016a1b806800000e1b00c0160380805a00d00000180c01c3b80807c0b401a00017101802c070100b411003400000602c0280e0201680300f8
  | 8, 3, 15 => 0xc0604701c0402d02400d00000180c01611c4480e02001a0000000060300701004801843b8000060300580e0201690980680001500c80c0160380805a00d00000000301802c0701028c019c0000301802c073f90201680340000060300580e0021682200680000000180c0160383105a00ce0000180c0170ec070100b401a0000030a80300580e02018c0340000060300581c02016825006800000c0600b01c3b83205a00d00000180c0160380805a87401a00005707a00c0600b02016803400007a00c060bc0160380805a8
  | 8, 4, 0 => 0x304080b0780380805a00d000001bdb01802c070100b401a0000030a8030058100b40181640000061d80600b02016825006800000c0600b01c0043205a00d00000180c14802c070100b401a00000316c0300580e020284034000006031ec00b01c0402d00680000302c00b01c0402d00602500016583d0060300580e02016a00000001802c0701014c1680338000060304800b01c0402d00680000000180c01629c0805a058e0000000301802c0701000c261c0003d0060300580e1220402d40000060300580e04e0042d0068
  | 8, 4, 1 => 0xc0600b14e0402d04a00d00001e8030a80300580e02016a00000301802c070ee0202840340000060300580e0201693780680000000180c0da1b00805a00ce0000180c76202c070100b401a00000301802c0706c0202840340000060300580e34204003087800000c0600b01c0402d43c00d00000180c0160380805a4d601a0000000060305a00b01c0400338004a20300580e0201682200680000000180c0160382d02200ce0000180b0380380805a08201a00000301802c3080e02016803400000000c0607d016038080067
  | 8, 4, 2 => 0xc0600b14e0380828e00d00000180c016038080a100c0c200000301802c0705a0440181640000b200c0600b01c0402f006800000c6680c01c0402d02400d00000180c0fa02c0701000c0b20000030ec02c070100b410403400000000c0619b0160380800670000000600b01c0405084400ce0000180c0162740701000c21e000003018a240580e02016803400031200c0600b08e03808006800000e1e80c0160380805a00d00000000301601407010142019c00000006030070100b409003380000000c0600b112038080067
  | 8, 4, 3 => 0xc0600b08e05c0701000d00000180c01611c070100c601a0000037ca0300580e020168034000006030070100b4090c2006800000c0600b0380380085a00d00000180c0160380800114201a00000301802c070100b412c034000006030058100b412803087800000c0600b01c0402d12e00d00000180c0160381385a00c2960000030181600580e02001843c0000060300580502016825006800000c0600b01cee00805a00d0000000030160402d04a082019c000030181b4058100b41280340000060303e80b01c168110068
  | 8, 4, 4 => 0xc0600b01c0402d0063ed00000180c0160382e05a04801a0000c30060300580e0202840340000061500601801c0402d00680003d40600b01c0402d04400d00000180c0160402d10909401a0000030181f4070100b40900340000060300580e87c0402d006800000c0600b01c6840805a00d00000180c0160402d05e00c0b20000033160300580e02016803400018200c0600b01c04003087800000c0600e0201681200605900000180c0160385c85a00c04a0000590060300584701c04003400000602c5380e020168208068
  | 8, 4, 5 => 0xc0600b24e0380805e00d00000180c0b002c070100b401a0000030ec0300580e02016807c000006030058100b412803012800000c0600b01c0402d3cf00d00016f00301802c070100b401a00003d0060300580e0201682f400001802c070100b410422006800000c0600b08e0402d00605900000180b01c0402d04100c21e0000000060300581000c0b043b8000061d80600b01c0042d006800000c0600b01c0402d0061a900000180b00a0380805a08201a00000301802c4e80e0201680340000061b40580e020168208068
  | 8, 4, 6 => 0xc80c0160380805a00ce0000003d0060300580e02021dc000c10060300580e0201680340000060300580e02008803087800000c0600b01c0405082400d00000180c65c1f40580e02001a00000301802c0705a044019e7400088000c0600b01c0402d00680000000180c016038081c100ce0000000301802c0b80e020019c000000060300580e02018c03380000602c070100b442420806800000ce980c0160380800610f00000600b01c0402d0447ae01a00000387e0300580e02016803400000000c0600b002168250067
  | 8, 4, 7 => 0x180b01c0042d04100ce0000180c0da02c070010b401a00000c016038080640b41100340000060300580e0024342d006800000c0580e0201682080602500000180c016038080620b401a00000301802c0805a094ff80340000071040600b01c0402d006800000c0580e0201695204100d00000180c016038080a100c29600000301802c9384701c04003400001802c0701004e1682200680006600180c016038080a100d00000180c01629c070010b401a00003d0060300584701c0402d400018600c0600b01c0242d0068
  | 8, 4, 8 => 0xc0600b01c0422285a00d00000180c17802c0701014201a0000030181f40580e02018c0340000060300580e0205c00308780006f00180c0160380805a00d00000180c88802c070100b401a0000030ec0300580e1b61680340000060300580e00216803087800000ccb00c01611c0701000d00000180c55a02c070100b401a00000301802c070100c60181640000060300580501c0042d006800000c0600b01d10c0805a00d0001778030181f40580e02001a000000006030058100b40181638000060300580e020168034428
  | 8, 4, 9 => 0xc0600b01c0402d13500d00000600b01c0402d33408801a0000030182040580e02001843c00007a00c0600b01c0402f00680000001e80301802c070100b4e0000000301802c0380e020019c0000301802c070100b408803400000000c0600b01c0405f006700000c0600b01c0042d10900d00000180c0160380805a88c01a0000033a60300580e0201680340000b200c0600b01c16811006800000c0600b01c0402d42000d00002c8030181f40580e02001a00000301802c0705a0c60880340000060303e80b01c040e08068
  | 8, 4, 10 => 0x300581c01c0402d04400d00006180301802c388100b401a0000030181b40580e1b21680340000060322400b01c0402d00680000f40180c01611c0701000d000001ae801802c070100b401a00000301802e2380e0201680340000060300580e00216803012800000c0580e0d00402d04100d00000180c0fa02c0805a00c0b200000310202c4f80e0201680340000b200c0600e02016812006800000c0600b01c244080a100d00000180c01c0402d06304801a0000c10060300580e0202dc03400001802c07368020168220068
  | 8, 4, 11 => 0x180c0300380805a00ce0000180c0160380805a00d12600000301802d9e80e0201680340000061d80606101c0402d00680000f40180c0fa02c070100b500000000301802c071a2020019c000035340300580e0201680340000060300584701c04003083800000c0600b01c0408805a00d0000018b601802c0805a09401a00000301802c070100bd0b803400007a00c0600b01c0402d02c8000b000180c0160380805a00d00000180c0160380805a39001a00000301802c070102e016803400000000c0600b01c168268067
  | 8, 4, 12 => 0xc0600b1dc0402d04a00d00003b00c0160380805a08801a00044b0060300580e0201680340000006600600b01c04031806700000c0600b01c0400300f10f00000180c0160380805e89401a0000000dc0300580e0201680938000065c40600b01c04003087800000c0600b24e0382d02200d00000600b01c0402d0446ce01a0000030a80300580e0202840340000060303e80b24e03808006800000c060810160380805a00d00000185401802c070400b401a0000000060300580e0202a40338000dc00c2d80b01c0402d0068
  | 8, 4, 13 => 0x3040180c0162640805a00d00002c80301802c070100c601a00000c01629c070100b4110034000006030070100b409171806800000c0606b0160380805a00d00022600301802c070100b401a0000000060300580e02001841b80000603005b9d01c0402d006800000c0600b0201682520500d00000180c0160402d04a00c0c200000301849c070100b40900340000060300580e0d00042d00680000000600b0201682504400ce0000180c10202c950100b401a00000316c02c070100b4104034000006030070100b4090e10068
  | 8, 4, 14 => 0x18760160380805a01ee000000030181f407010212019c0000c016014070100b41100340000181600580e1220402d006800030c0180c0160402d04a00d00000180c8a002c070100b401a0000000160380805a0821100338000181b40580e02016822006800000c0600b01c0402d00601f00000180c0160380805a89e01a0000032e20300580e0201680340000060300580e89c0402d006800000c0600b01c0402d00689b00000180b01c3b80805a08201a000003016038360100b410403400000603005810002168250068
  | 8, 4, 15 => 0xc0607d016038081f800d0000018b601802c070010b401a000059006030058100b40181640000060300580e02016a29006800000c0600b08e3380701000d00000000301802c0707f0b4019c0000301802c0805a0c601816400001802c070100b411003087800000c060810160380805a06100000180c1a21b40580e02001a00003d0060300580e0b408803400000602c070100b41040303080000000180c01c0403e05a00ce0000180c0160380805a00d14600003d0060303e80b01c0400340000060300580e020168032048
  | 8, 5, 0 => 0xc0600b01c1b00085a00d00000180c0160380805a00c0ca00003d0b200c0600b01c0402d40000dc00c0600b0f20402d00680000f40180c0160380805a0c70000618030160380805a08201a00000301802c0805a09502003400000000c0600b00e0402d006700000c0600b08e038080a100d00000180c0160380805a00c45600003d006030070100b409003400000603005c5301c0402d00680000300580e0201688484400d00000180b01c0400085a08201a00000301802c0705a3f0088034000006030059bb01c0402d0068
  | 8, 5, 1 => 0x600b01c0042d04400ce0000180c0165f0070100b401a00000301802c0745502001843c000006030058100b4128030a5800000c0600b01c0401f05e00d0000000030184800580e020019c000034a20300580e02016803400001802c070100b411003012800000c0600b01c0422a05a00d0000cc00301802c0805a09401a00000301802c9380e02018c03400000655c0600b01c0402d006800000c0600b01c3b80085a00d00000000301802c0705c0b4019c000030180380805a3f0090034000006030058100b4128120068
  | 8, 5, 2 => 0xc0600b24e0402d00605900000180c01611c0701007c01a0000000182400580e02016803380000015c1e80301802c0805a70003d40180c0160380800610f00000180c0160380805e09401a00000301802c070102200181840000060300400b01c0402d0068000f0c0180c01c0402d02400d00000180c8ae02c070100b401a0000030183440580e0201680340000060300701079616812006800000c0600b01c0042d00606100000600b01c0401385a00c04a0004560060300580e0201680340000dc00c0600b01c0402f0068
  | 8, 5, 3 => 0x185401802c2381000ce0000180c0160380805a00cfa60000038540300580e02018c03400018600c0600b01c0042d006800000cb880c07e0380805a00d00000180b01c0402d04100c2960002d10060300580e0b40880340000060300580e0201040308780000300580e0206c42d04400d0000cc0030160380805a08201a0000000060300580e0202840338000060305e00b0201682500680001b80180c01611c0701000d00000180c0160380805a09a01a0000030160380805a04810403400000000c0600b01c1002d0067
  | 8, 5, 4 => 0xc5e00b01c0402d04100d00000180c0160380805a80801a00000301802c6e00e0201680340000061500600b01c0402f806800000c0600b01c3b82d00614b00000000301802c0705e044019c0003d0060300580e02018c0340000060300580e0201694c806800000c0600b01c0402200610f00019280301802c070100b401a00000301802c0745502016803400001802c070680201682200680000f40180c01649c070100b500000000301802c070100de019c000030191600580e0201680340000060300580e0029202d0068
  | 8, 5, 5 => 0xc0600b01c0402f26f00d00000180c0160380806400c21e00000301802d1100e0b40880340008b200c0600b01c0402d006800000c0600b01c1685082200d00000180b01c3b80808f0b401a0000000060300580e0121680338000060303e80b01c04050806800000c0600b01c0402f26b00d00006080301802c0703e0b401a00006e0060300980e0201680340000060300580e02009c0308780003d40180c0160380805a00d00000180c016038080a100c0b20000030182040580e02059c0340000060302600b01c0402d0068
  | 8, 5, 6 => 0xc5b00b00a0380805a00d00000180c0160380085a00c2960000030a8030058100b41280340000071680600b01c0402d00680000f40180c0160402d00605900000180b01c2440805a08201a00000301802c0705a0443540340000060300580e0201682080680001b80180c0160383105a00d0000cc00301802c070010b401a0000000060300584701c08803380000000c0600e0201781200670010540180c0160380805a00d00000180c0160380085a04801a00000c016070070100b40180940000060300584701c040d00068
  | 8, 5, 7 => 0xc061870160140701000d00003700301802c0705a04401a0000030182f00580e0021680340000dc00c0607d01603808006800000c0600b01c0f82d02200d00000180c016038080270b401a0000030181f40580e0200f80340000060300583f01c0402d00680000000180c08e0380802400ce0000180c0160380805a10401a0000590061600580e0201680340000060300580e0201682200680002d80600b01c0402d04400d00000000301802c070102ec019c0000301802c070100b4f5c034000006030070100b4284120068
  | 8, 5, 8 => 0xc0600b0380380800610f00022d80301802c070100b401a0003660060300580e0201680340000060300580e0b408825006800000c0600b01c040d884400d00000180c0fa02c0701009401a00000c016038770100b41100340000061500580e02016820806800000c6300c0160380805a00d00000600b01c1b00805a08801a00003d0060300580e020168fc40000060300580e3420402f00680000000180c14802c0701000ce0013100301802c070100b401a00000301802c070102be1680340000060300580e0201fc2d0068
  | 8, 5, 9 => 0xc0600b01c04137806700000c0600b01c0402d0068bb00000180c0160382e0100b401a000000006030058710201680338000060300584701c6840800680000300580e0201682200606100000180c016038488010b401a0000000060300580e06c1680338000dc00c0600e02016812006800000c0600b01c0422e05a00d00000000301802c070104d6019c0000301802c0705a0448840340000060300701007c168120068
  | 9, 0, 0 => 0x300580e0201682200670060300580e1dc0402d00680060300580e0d80402d00680062d80600b01c0402d00680060300580e0d00402d006800000c0600b01c0042d00670060300580e0201680301280060300580e0201688480680060300580e0201680308780060300580501c0402d006800000c0580e0201682080670060303680b01c0402d0068006030058a701c0402d006800000c0600b0201682500670061d80600b01c0402d00680060300581c01c0402d0068
  | 9, 0, 1 => 0x60300580e0201683180680060303e80b01c0402d00680060300580e0201680302c800000c0600b01c0402d00670060300584701c0402d006800000c0600b01c0400308770060300580e0201682f00680061500600b01c0402d00680060300580e1220402d00680060305e00b01c0402d00680060300580e020168030a5833000c0600b01c0402d00680060300580e02016812006818600c0600b01c0402d00680060300580e0200042d00680060300580e020168030308
  | 9, 0, 2 => 0x60302c00b01c0402d00680060300580e3420402d006800000c0600e02016812006700000c0600b01c16811006700000c0607d0160380800670060300580e020168d000680060300580e0201682500680dc00c0600b01c0402d00680060300580e0200f82d006800000c0600b08e0380800670060300580e02016850806800000c0600b01c0402f00670060300580e020168fc006807a00c0600b01c0402d00680060300592701c0402d00680b200c0600b01c0402d0068
  | 9, 0, 3 => 0x60300580e0201902d00680060300580e02009c2d00680060300580e0201682200680060300580e0201682080681ea00c0600b01c0402d006800000c0600b01c0405080670060300580e0201680300f80065c40600b01c0402d00680060304080b01c0402d00680060300580e0205c02d00680000f40180c0160380805a70060300580e02016811006800674c0600b01c0402d006800000c0600b0201680302c718200c0600b01c0402d006800000c0600b01c040318067
  | 10, 0, 0 => 0xc0600b01c0402d0067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffdbf03ffcff7f3ffcbfffffffffffff000000000000000000000000ff000003ffc00000ffdbf03f00000000000fffff00000000fffffffc0000000000000000ffcb4003ffc03c0000000f0000003cc3cf300000ff03f03f00000000000
  | 0, 1 => 0xfc000fffc00000000000000000000ff03f03ff0fc3f3ff03fffffffffffff0034bffc003fc000fffc0000ffffc003ffc03fc00003ffc0ff003fc3fff00000f0c0003c00f33c33cf3e3c3800000f0000f3bcf3cf3e0000f0e00000fff38003ffc
  | 0, 2 => 0xffd80000fcff4003fc80000000000000ffff7f3c00003c00c0c00f0000c33cc3cf300000ccd80000ffcb4003ffc03fc00003ffc0ff003fc0000fffff000000000000000000000000ffdbf03fffcb4003ffce3c38f0e00f3c00f3bcf3cf3
  | 0, 3 => 0xffdbf03ff0fc3f3ff0303c0000000f0000003cc3cf303ff600000000ff003fc000003fc000000000ff003fc000000000ccd80000ff000003ffcfffff0003ffc000000000000fc00000000000ffffff3c000000000003f000ff003f03fff
  | 0, 4 => 0xe3c380000000000f3bcf000000000c0c00000ffcb4003ffc00000ff03f03ffcff7f3ff03fc03ffffc003f00ffc03c00000000ccd80000000000000001c3c70f1ff0c3ff0c430c30c00000ffdbf03fffff7f3ffff00000ffd80000ffff4003ffc
  | 0, 5 => 0xff000003ffc00000ffdbf03ffcff7f3fffb03fc0ccdbffc00000000000000000ff03f03f0000000000000000ccdbf000fcff7f3ffcb00000ff03f03fffff7f3ffff00000ffdbf03f0000000000000000f0c0003cfcff7f3fcc3
  | 0, 6 => 0xfcff7f3c000e3c38f000003c00f3bcf3c0303c3000000f0000003cc3cf3e3c00f0e00f0000f3bcc3cf300000ccd80000cccb4003ef8fc000fffff03f0000000000003ff60003ffc00000000000003fc00003ffc000000000000
  | 0, 7 => 0x3c0000000f00ff003cc3fffe0000f0e0000000f38003cf00000000000000ffffffffffffffff00000000ff003fc000003ff60003ffc00000000000003ff600000000ff003fc00000000000000000ffff4003ffcfffff00240fc0030080c0034
  | 0, 8 => 0x3336ffdbfcbffcff7fbffcb000000003f000fcff7f3ffcb00000ffdbf03fcccb40032c800000ffffffff00000003fff03c00ccd80f0000003cc3cf303c30c0c00f3000c33ce3cf303fff0003ffff00003ffc003e0000f0e0003c00f3bc33cf3
  | 0, 9 => 0xe3c38f0c0003c00f3bcf3cc303ff600000000ffff7ffc000fc3fffffff0ffffffc33c30c03ff600000000ffcb7fe8000fffffffffffff00fffffc003fffff00fc0fc00f03c0c00fce3c3800000000fcfffffc00000000f0c0003c00f33c33cc3
  | 0, 10 => 0xff03f03ffffffffffff0333600000000fffffffc00003fc0ccdbffc0cccb40032c8fc000fffff03fffffff3ffff00000ccd80000ffcb40032c8fffff3327ffff0034bffc00303ff60003ffc0ff003fc0000fffff00240fc0fffffffffff
  | 0, 11 => 0xccdb8032cccb722b2cafccc93324734d33348d54d351fc070f1c0f03000c7ccfcf3ffc3ffffc0f3f00fffcffcf3fc000fffc0000ffffc00000003336ccdb8cb2cccb72ab2caffffffffc0000ffffffffffcfc00000000000ffffc000000
  | 0, 12 => 0x3ff6ccdbfff200000000000e3c38fffbff3ffcffffffffbe3c3800000000f0ffbffc00000000f000003c00f03c33c030333600000000cccb72a8000e3c38f0e00f3c00f3bcf000003fc00003ffc0ff000003ffc00000ff03f03ff0fc0003f00
  | 0, 13 => 0x3336ffdbfcbfcccb72ab2caffffffffffffffffffffc00003fc0ff03fffffffc3ffffff000000003f000f0003f03f0303fc0ccdbffc0ffcb7fc3fff1c3c7f0e00f3cff0c430fcf3ffc39f3e40f3d00f7bcf7cf300000ff000000f0fc0003f00
  | 0, 14 => 0x3300ffdbfc80fcff7f83fcbfffffffffffffffffc003ffcfffff0003ffc0ff003fc3fff03f0000038f80cc003ec3efb00000ffdbf03fcccb722b2ca03ff6ffdbffff00000000000000000003f000f0fc3f3ff0303ff60003ffc0ff003fc3fff
  | 0, 15 => 0xe3c38f0e00f3c00003cc3cf303fff00000fc0000000c000003ff6ccdbfff2ffcb7febfff03fc00003ffc000003cc3cf300000ccd80000ffffc003ffcfffff00240fc00000000000000000ff03f03ff0fc3f3c00003c30ccd80f3000c33ce3cf3
  | 1, 0 => 0x3336ccdb8cb20000000000000000ff03f03fff000003ffc00000ffdbf03ffcff7f3ff0303fc0fffc003fff003fc000003336ffdbfcbf00000000000fffffffffffffcccb40032c8fffffffffffffff003fc3ffffc009ffffffff00008003fff
  | 1, 1 => 0xfc000fffc000000f38003cf003336ff03f03ffcff7fbff0300000fffffffffffffffffff03ff6c0c00f3000c33ce3cf300000ffdbf03f00f33c33cc3000000003f000fc003f03fcb0333600000000fcff7fbc00000000ff03f03f00000000000
  | 1, 2 => 0x3fc000000f0000003cc3cf300000ff03f03ffffc3f3ffff00000ccd80000ffc80003ffc03ff6ff03ffff0000000000000000ccd800000000000000003ff6ff03f03fffff7ffff030000000000000f0fc3f3c000fffff00000000ffffc000000
  | 1, 3 => 0xfc000fffc0000ff000003ffc03fc000000000ffff7ffc00003336ffdbfcbff0fc3f3ff03ffc38fffc0f3c0000000000000000cc000000ffcb4003ffcfc00000000000ffffc003ffc00000f000003cf0fc3f3fc03033360000000000000000000
  | 1, 4 => 0xffffffffffffff0fc3f3ff03fffff0000000000f3bcf0000e3c38f0e00f3c0000000000003ff60003ffc0ffcb7febffffccc9cc278372c3c8b26b23603fc0ffdbffffffff7ffffff00000ccd80000cccb40032c800000fffff03ffcff7f3ffff
  | 1, 5 => 0xfc000fffc000000003ffc00300000ccd8000000c30003cf003f36ccdb8fb2cccb7eebefbff30933278c8dcc34b2972ca03c30ccd80f30ffcb7ce3fff00000ff03f03ff0c83f2bf0303030ccd80c30cccb70a32ca1fc380f1c0f3cff0c7cf030f
  | 1, 6 => 0x3336c0c00c30cccb72ab0c2fffc0ffffffc0ffffffc3fff03c30f0c00f3c00f33cf3cf303ff6ccdb8cb2ffcb7feb2ca00000ff03f03ffcff7f3ffcbe3c38f0c00c3c00f3bcf3cc303fc0ccdbffc0ff003fc3fff0333600038c8000000000000
  | 1, 7 => 0xffc38fffc0f3c00f3bcf3cf303336ccdb8cb2cccb72a80000333600000000ffff7fbc000e3ff8f0e3fffcfff3bff3fff00000ffd80000ff000003ffcfffff0000000000003cc0000ffffff0e00f3c00f3bcf3cf303ff600000000ffcb7fe8000
  | 1, 8 => 0xfffff0027ffff0000bffc003fc000fffff03fffffc003ffc00000ffd80000cccb40032c800000ffdbf03fffffffffffffffff0003ffc0fffffffffff03030ccd80c3000c330a30c2ffffff0e00f3cffffffffcf300000ff000000fcff4003f00
  | 1, 9 => 0xff03f03ff0c80003f00033000003fc80fc003f83fcbfc03ffffc003fffffc03fffc0000000d80000ff034003ffc03000ccd80c00cccb70832cafc03ffffc003fff003fc3ffffc0093324000dfffffffffff0000000fc0fc0f0fc3f3c0fc
  | 1, 10 => 0x3ff6ffdbfffff0fc3f3ff0303336ffdbfcbf00000000000003c00003f0c0ff00030030cfffff00fc0fc00000000000000000fffc0000ffcb4003ffc03ff6ffdbffffff003fc3fff03ff6ffdbffffffff7ffffff03ff6ccdbfff2f0c83f2bf03
  | 1, 11 => 0xffd80000fffc0003ffc03c36ccd80f3200cb7cebcf30330000038c80ff003283ffe03336ffdb8cb2fcff72abfcae3c38f0e00f3c00f38003cf0fffffccdbfff20000000000003c00f0000f3c00f03cf3cf3fffffffffffffffcb4003ffc
  | 1, 12 => 0xffdbf03ffcff7f3c000fffff0027ffff0300bffc03700000ccdbf000fccb7f03fcb00000ffd80000ffcb4003ffc0333600000000ffcb72abffcfffff00fc0fc0fffffffffff00000fffffffffffffffc000fc03f00fff000f003ff03f03
  | 1, 13 => 0x3c00f0c00f3c00f33cf3cf3fffffffffffff00f3bcf3cf300000ff03f03f0000000000000000ffdbf03ff0ff3f3ffc3fffc0ffffffc000000000000033363324734dcccb72a8d3500000ccd80000cccb4003ef800000ff03f03f00f03c33c03
  | 1, 14 => 0xff03f03fffff7f3ff0303336ccdb8cb2fcff7fbf2cafffffff03f03ffffffffff03e0000f0e0003c00f38003cf000000ffdbf03ffccb7f03fcbe0000fcf80000fffbc003ffc00000ffc3f03ff0ff3f3fff300000ffdbf03ffcfc3f3ffcb
  | 1, 15 => 0xcc03f032f0c83f2bf0300000ff000000fffc0003ffc03ffffffc000000003fffffc03ff6cc03f032ffcb7febf03ffffffffc00000000000000003fff00000fc0ffffffffffffffff00240fc03334bffcd3703fc0ffdbffff00000000000
  | 2, 0 => 0xffffffff00ffc03ffff000003303f03f00343f3c003e03c7f0e3f0c300f3830fcf000000ccd80000ffcb4003ffcfc00900240000ffffffffffffffff00000000ff000000000fc00000000000ffffc00000003ff6ccdbfff200000000000
  | 2, 1 => 0xccd80000ffcb4000000fffff00000f00ffffffffcf303c000000000000003cc000003300ccdb8c80cccb72832cae3c38f0e00f3c00c30003cf000000cc03f032f0fc3f3ff030330000038c80cc0032832ca03ff60003ffc0cccb72a8000
  | 2, 2 => 0xcc000000f0c80003f00000000003f00000000000000ffffff0e00f3c00000000000e3c38f0e00f3c00c33ce3cf300000ffd80000f0fc0003f0003c00ccd80f00cccb7cc3efb03ff600000000fffc3ffc00003ff6ccdbfff2cccb72ab2ca
  | 2, 3 => 0xfffff00240fc0fffffffffff00000ffdbf03fffffff3fffffffff00240fc0000080c000003fffff000fc0f0fc00c3f00fc0000003ffffffffc00000303336ccdb8cb233348d54d3500000ffdbf03ffcff7fbffcbe3c38fcf80f3c00f3bcf3cf3
  | 2, 4 => 0xe3c38ffe3ff3ff0ffbfffff3fffffccfc0fc0ffcbc0c3ffcfc3fffffff0ffffffc33c30c03f3600000000fcff7ffc000ffc00fffc0f0000003cc3cf3fffffffdbf03ffffffffffcb03336ccdb8cb20000000000003ff6ccdbfff2ff003fc3fff
  | 2, 5 => 0xffdbf03ffcff4003fc803fc00003ffc000003fc0003fffff00240fc00f03c0c00fcfc03ffffc003f00ffc03fffffffff3327ffff3334bffcd3700000ff03f03ff0003f03f0300000ffdbf03ffffc3f3ffff03ff6c0c3fff0ffcb7febfff
  | 2, 6 => 0x3ff6ccdbfff2ffcb7feb2cae3c38f0e00f3cff0c430c30cfc03fffffffff00ffc03ffff03fc00003ffc0ff0000000001c3c7f01c00fc0ff07c33c0f03ff60003ffc0ffff7ffffff00000ccd80000ffc30003ffc00000fffc003ffffffffffff
  | 2, 7 => 0x3fc00003ffc000ffc03c000003c60c1bf0c2ff08430830c00000ffdbf03ffcff7f3f2c800000ccd80000ffff4003ffcfc009fffc003f00ffc03c000000000003f000ff000003ffcfccc9002403400300804003403fc00003ffc000003cc0000
  | 2, 8 => 0xffc0933240f0d0034bcd7cf303336cc038032cccb72ab202e3c380f1ff0c300f3bcf030c1c3c70f1ff0c300f3bcf3cf31f0f1c3c47c7133c731a71c60333600038c80cccb72ab2ca03336f0c00c3cfcff7fbfcc3033000003fc80ff003f83fff
  | 2, 9 => 0x3ff60003ffc0ff003fc3fffe03f8f0e3f0fcfff3833030c003f6ccdbf0f2ffcb432830cfc009fffc003f0034801400000000fcd80000fffb4003ffcfc03f3324003f0034803c000fffc0ffffffc000ffffc0003fffff00000000ffcb4000000
  | 2, 10 => 0xfc000ff03f03fffffff3ff03e3c38fcf80f3cfffbfcf3fff00000c0c0000000c30003cf000000ff03f03f0f03c0c00fc00000ffdbf03fffff7f3ffcb00000ffdbf03ff0ff7f3ff0300000ffdbf03fccfb7c33ecb0333600000000cc003280000
  | 2, 11 => 0x3030f0c00c3c00f33cb3cc3ffffffffffffffcff7f3ffcb00000ff03f03fc0c8322b20203c30c0c00f3000003cc3cf300000fcd8003cfcff7f3fecbe3c30f0e00f3000f3bce3cf3fffff3327ffff00fffffc003fc3cf3f3ff0cfff3cc31c30c
  | 2, 12 => 0x3336ccdb8cb2cc0032832cafffff00000f0000003cc3cf300000ffdbf03ff0fc3f3ff0303fc00003ffc0ffcb7fc3ffffffff0000000000000003ffffffffccd80000ffffffffffc0000000000000ffcb4000000e3f3e00000000fcfffffc000
  | 2, 13 => 0x3ff6ccdbfff2ffcb7fe8000e3c38c0c00f3000f3bcf3cf300000f000003c00f03c33c0300000ffdbf03ffcff7f3ffcbfc03f0003ffc000ffc03ffff03fc00003ffc0cc0032832ca0003f0000003fff00003fffc03c3000000f0000c33ce3cf3
  | 2, 14 => 0x3fff0003ffffffffc003ffc0000000000000cccb4000000fffff00000000ffcb7fe8000fc03ffffc003ffffffffffff03fc0ffdbffc0ffff7fc3fff00000ffdbf03ffc003f03fcbffc38fffc0f3cfffffcf3ffffffffffffffffcccb72ab2ca
  | 2, 15 => 0x3fff00000000cccb7ffc00003c0000000f0000003cc000000cc9ccd8734dcccb4d572c9fc000fffff03ff0fc3f3ff0300000ff03f03fcccb400000003f3600000f0000003cc3cf3fffff00fc0fc0030080c00fc00000ff000000ffff4003ffc
  | 3, 0 => 0x3336ccdb8cb2ffcb72abffee3c38f0e00f3c00f3bcc3cf303fffffdbfffffcff7ffffcbfc000fffc000000ffc00000003fffccdbffffcccb7fff2cb03ff6ccdbfff2ffcb7febfff00036ccd8003200cb402800000000ff03f03ffffc3ffffff
  | 3, 1 => 0x3336ccdb8cb200c330a30c203ff6ccdb8ff2cfcb72eb2fe03f3eccdb8fbecccb7efb2cbfffff00fc0fc00003c0c0000ffc00fffc0f00fffffcc3fffe3c38f0e00f3c00f38000000fffffffdbfcbffffffffffcbfffff00fc0fc00c0340800c8
  | 3, 2 => 0x3ff6ccdbfcb2ffcb7febfcbff336fffffcbfffffffbffffffffffffc0f3c00f3bcf3cf3fccc9ff27f37ff3fcbf7ff3700000ccd80000ffffc003ffc03336ccdb8cb2000000000001c3c70f1ff0c3ffffc33c30cfc000fffc000033348003ffc
  | 3, 3 => 0x3fc000000000fffc3ffc00003ff6ffdbffffcccb72ab2ca03336ccdb8cb2cccb40032c803336ccff8ff2cccb72ab2fefffc93327ffcdff34bfd7fff033360003f000fccb7fabf03fffff00000000fffffffc003fffffccdb8cb2ffffffff2ca
  | 3, 4 => 0x3f36ccdb8cb2cccb7eeb2ca03ff6ccdbfff200c33ce3cf303336ccd80000cccb72ab2c803336ffdbfcbfffff7fbffff03336ccdbfff2cccb72abfff03f36ccdb8fb2cccb7eebefbe3f3efcfb8fbeccfbfefbefb03030c0c00c3000c330a30c2
  | 3, 5 => 0xfffc900000000ff34bfd400003ff6ccdbfff2cccb7eebefb03336ffdbfcbffcff7fbc000fffffffffffff00f3bcf0000e3c38fffc0f3c00f3bcf3fffe3c38f0e00f3c00f3bcf3fff03fffccdbffff00003ffc003e3c38f0e00f3c00000003cf0
  | 3, 6 => 0x1c3c70f1ff0c3ff0c430ffff03f36ccdb8fb20000000000003336ccdb8cb2cccb72abefafccc9ffffffff33348d57fff0000000000000f0fc3f3fc0303336ccdb8cb2cccb7eabecb03336ffffffffcccb72abfff03c0000000f00ff000003ffc
  | 3, 7 => 0x1f3f7cfdffcf3ffcf73af3ce003060c1b8082cc08420820803336ccdbfcb2fccb7fabfcb03336ccdb8cb2fffffffffff03fc000000000ff003fc3ffc03ff6ccdbfff2ffc83febfffe3f3efffbffbffcffffffffb03f3600000000cccb7ee8000
  | 3, 8 => 0xfc03ffffc003f00fffffc003fffff00fc0fc00f03c0c000003ff6ccdbfff2cccb7feb2cb03336ffdb8cb200000000000fc03ffffff03ff0ffff3ff0300000ff00003f00fc003c000fc0093324000d00348014000e0000ffe3f03ff0ffbf3fff3
  | 3, 9 => 0x3fff0003ffc0ff003fc3fff03c00f0000f0000f03cc3cf3e3c38f0e00f3c00f3b0a3cf203036ccd80c3200cb70ab0c203c00ff03ff3ff0fc3fffff3000000000000000003c03c03e3ffff0e3ffff00f3bfffcf303c3800000f3c00003cf0003
  | 3, 10 => 0xffffffffc0fff00ffc0fc000ffffffffff03f00000000000fccc90024034000000000000fc000fffc0000ffffff3fffcff336ffff8cb2fffff2abffe03336ff03f03fcccb72a8000fffffffffffffffffc00000003336ffd80000fcff7fbffc8
  | 3, 11 => 0x3300ffdbfcbffcff7fbffcbfccc9ffffffff03008043fffff336fffffcbf000000000001c3c70f1ff0c3ff0c7ffc30ffc000fffc003fffffc003ffc0333600000000cccb72a8000fccc900240340fffffffffff03ff600dbffc0ff037fc3fff
  | 3, 12 => 0xfccc9ffffffff0000000000003ff6ccdb8cb2ff003fc000003336fcdb8cbeccfb7ebbecb03fc00003ffc0ff003cc3fff00000ff03f03fffffff3fffffffff00000000ffffffc000003336ffdbfcbffcff7f3ffcb03fffffffffff00003ffc003
  | 3, 13 => 0x3f03f00003f3c003fccc9ff27f37f00000000000000000000000000003c03cf300036ffdbf03ff0ff7f3ff0303336f000003cccfb7ebbc0303ff6ffffffffffcb7febfff0300000000c00000030830c2fffff00000f0000000000000
  | 3, 14 => 0xfffffffffffff00003cc3cf303c0000000f000000000000003336ccdb8cb2cc08420820803336ccdb8cb2ffffffff2ca00000ffffffff00000003cf300000ff03f03fc0c8322800000000f000003c00f3bcf3cf303fffff03fffff0fc3ffff03
  | 3, 15 => 0x3fff0003ffc000003ffc003fcc083324030c33348c50d35fc000fffc0000ff00000000003336fffffffffffffffffff0000000000000f0fc3f3ff03e3c380000000000f3bcf3c0303ff6ccdbfff2fffffffffff00000cc038032c0c8322b202
  | 4, 0 => 0xfc000000000003334800000003ff0ccdbfff0ffcb7fe3fff0333600d80c800c0340800c8fccc93324734d00000000000ffffff0fc0ffc00f3bcf3cf3fc0090024000000008000000fccc900fc0fc0030080400fc03ff6ffdbfcbfffff7ffffcb
  | 4, 1 => 0xe3c38f0e00f3c00f03cf3cf3fccc93324734d03008040d350333600000000fffffffc000fffff00fc0fc00f03c0000fc0000000000000cccb72ab2cafc000fffc0000fffc0003ffcfffffffffffffff000003ffc1c0000f1ff003ff0c430c30c
  | 4, 2 => 0xccd8000000c300030c0e3c00f0e00f3c00f3bcf3cf303336ffdbfcbffffffffffff03ff6ccdb8fb2ffcb7febefb1c0c10304704133040104104fccc93300700d33348d54d0100000ff03f03ff0fc3f3fff303336ccdbfcb200000000000
  | 4, 3 => 0x3ff6ccdbfff2ffc33fe3fffe3c38f0e00f3c00f3bcf3c0303ff6ffdbfffffcff7fbffcb03336ffdb8cb2f0fc0003f0000000ff03f03f00003c03c03e3c38f000003c00f3bcf0000e3c38f0e00f3c00003cc0000000000000000000ffc03c000
  | 4, 4 => 0xffffffff00003fffffffffff0f1ff0c3ff0c430c30c03336ccdbfcb2f0003f03f0300cc90000734d00000d5400100000ff03f03ffcff7fbffcb1c3c7ff1ff0fffffc7f3ff0f000000f03f003f00c030c30003ff6ffdbffffffcb7febfff
  | 4, 5 => 0xfffffccfc0fc0cfcbc0c32fc03336fcdb8cbe00f03c33c03fc0c93324704d33348114104fccc93324734d33000d40d35fc0003324000000000000000fccc90000734033348d54d3500000ffd800000000000000003fffffffffffcccb7ffffff
  | 4, 6 => 0xe0000f0e0000000f3bc03cf3fc0093324000d33348d54d3503f36ffdbffbffcff7fffffb03ff60003fff200003fe800303336ccdb8cb2000032a8002fffc93327ffcd0000000000003336ccdbfcb2ffcb7fabfff00000ccd80000cc0000032c8
  | 4, 7 => 0x36ffd8003f00ff403c000ff33600000000ffffffbc000ffc3800000000fffffffc000fc000fffc003f00ffc03c00003336cfdbfcb3fccf73af3ca1c3c7001c00c00f00400000c03fffccdbffffffcb7ffffffe3c38f0e00f3c00f3bfffcf3
  | 4, 8 => 0x3ffc0ff000003fff03336ffdbfcbffcff4003fc803fffccdbffff00000000000fc000ccd80000ffffc003ffc00000ffffffff00000003ffc03336ff000000fcff72abf001c3c7fffff0ffff0c430c30c03fc000038c80ff003fc32ca
  | 4, 9 => 0x333600000000ffffffffffffccc9002403400f03c0c00fce3c38f0e0003c00f3bcf3cf303336ccdb8cb2ccfff2bf2ca03ff6ff03ffffffff7fffffffc009ffffffff00348017fffe3ff8f0e00f3c00f3bcf3cf3000000000000000000003cf0
  | 4, 10 => 0xfccc90000000000000000000e3ffff0e00ffc00f3bcf3cf3e3ff8f0e3fffc00000000000fc000ff27f03ff3fcbf3ff3703f3600000f00cccb7eebcf303f36ccdb8fb2cccb72ab2cafc000ffffffffffffc003fff00000fffc000000000003ffc
  | 4, 11 => 0xe3c38fffc0f3f00f3bcf3cf3fc000ffff8032fffff22bffe000000000000033348d54d3503336ff03f03ff0fc3f3ff03fc000fffc0000ffffc0032c8fc000ff000000ffffc003ffcfffff3327ffff00000000000fffffffffffff00f38003cf0
  | 4, 12 => 0x3fc0ccd80000ffcb7fc32c803336ccdb8cb2ffcb7febfffe3ff80003ffc0fff3bff3ffffc000fffc0000f0ff8003ff0ffc3ffffc0f3f00f3bcf3cf3fffff0003fffffffffffc00303fff0000000000003ffc00000000ccdb803200000000000
  | 4, 13 => 0xfccc90000000033348d54000fc000fffc0000ffffc003f0003fc00003f000ff003fc3fff00000ccd80000cccb4000000fc0003324000033348000d34003c70003f0c30000030c000e3ffefcfbfffefffbfffbffffffc000000000fffffffc000
  | 4, 14 => 0xe3c38f0e00f3c00f3bcf30c203ff600d80fc00f0340c00fc000360000000000cb402800000036ccd80032cccb402b2c8e3ffff0e00f3c00f3bfffcf31c3c70f1ff0c3ffffffffffffccc93324734d00348d5400103336fffffffffcff7fbffff
  | 4, 15 => 0xfccc9ff27f37f33348d54d3503fffccdb8ff2cccb72eb2cae3c3800000f3c00f3bcf00031c3c00f1ff0c0ff0c430030c03336ccdb8cb2ccfbfefbefbe3c3800000f0000003cc3cf300036ccd800320000000000003fff0003ffffff0c7ffc30f
  | 5, 0 => 0xfffc93327ffcdff003fc3ffffc000fffc000000f3800000003336ccdb8cb2fffff2abffe03ff600000000cccb72a800003c0000000f0000f3bcf3cf303336cfdffcf3cccb72ab3cefc000fffc0000ffffc003cf0ffc3ff0e00f3c00fffcffcf3
  | 5, 1 => 0x3336ccdb8cb2c0c8322b202fc009fffc000dffffc017ffc0000000000000ff0c430c30c033360c1b8082cccb72a820803fff0003ffffff003ffffff1ffc70f1fffc3ff0c7fcffff03336ffdbfcbffc003f83fcb
  | 5, 2 => 0x3ff6ccdbfff2ffcb7fc3fff00000ff03f03fc0c8000320003ff6ccdb8cb2cccb72ab2ca03c3800000f3c00003cf3cf303fc000000f0000003cc3cf3ffff6fffffff2ffffffebfffe3c38f0e00f3cfff3bcf3fff03fc00003ffc0cc003ec3efb
  | 5, 3 => 0x333600038cb2cccb72a8002e3c38f0e00f0000f3bcf3cf300000ccd80000ffffffffffffccc93324734d00308c50c3103030ffdbfc3ffcff7fbffcbfc3c7fffff0c3ffffc30fffc1c0000f1c0000ff0c400030cfffff00000000fff3bff0000
  | 5, 4 => 0x3c00f0e00f3c00003cc3cf30000000000000cccb40032c8ffc00fffc0f0000000000000fffffffffffff00003ffc003e0000f0e00f3c00f38003cf300000ff1ff0fff0fc3f3ff0f03ff6ccd80000ffcb7febffc00000ff03f03ffffffffff03
  | 5, 5 => 0x3fc00003ffc0ff003283ffe000000000000000000003fff0000000000000ffffc003ffcfc000fffff000ffffff03fff03336ccdb8cb200cb4028000fc000fffc0000ffffc003ffce3c38f0e00f3c00fffcffcf3033360000000000c330a0000
  | 5, 6 => 0x3ff6ccdbfff2ffff7ffffff0333fccdb8cbfcccb72bf2cafffff00fc0fc00f0000c00fcfc03ffffc003f0000000000003fff0003ffff00003fc000303336ccdb8cb2cccb7fff2cbe3c3ff0e00f3f00f3bcffcf303336fcfb8fbecccb72abefb
  | 5, 7 => 0xcccb7228000fc0000024000003008000034fccc93324000033348d54d34fccc900000000f3fcbf7c0000000000d800000c0340000c8e3c38ffe00f3f00ffbcffcf30333600000c00cccb72ab0c203ff60000000000000000000
  | 5, 8 => 0x3ff6ccdb8cb2ffff7fff2cafffffffffffff00000000000fffff00000f00fffffffc0001c3c70f1ff0c3ff0c400030cfc000fffc000000000003cf0fc000fffc003fffffc03fffcfffff00000000fffff2a800003fff0003fffffffffffffff
  | 5, 9 => 0x1c3c70f1ff0c3ff00030030c03fc00003ffc0f0003fc3ff300000fffff03ff0fc3f3ff0300000ffffffffcccb4003fff03fc00003ffc0fffffffffff03ff6ccdbfff2ffcb72abffe00000ff03f03ffffc3f3ff03fccc9ff27f37ff0fc3f3ff03
  | 5, 10 => 0xfffffffffffffff003fc0000003c70003f0c3ff0c430c30c03f0000038f80ff003ec3fff03fc0f003fffcfff03ff3fff00306ccdb8082cccb420b2c803ff6ccdb8cb200000000000fffff0f1ff0c3fffffffc30c1c3c700000000ff0c430c000
  | 5, 11 => 0xe3c0000000f0000f3bcc3cf3fc000fffc0000fffffffffff03ff6ccdbfff2fccb7fabfcb03c00f0000f3c00003cc3cf3e3c38f0e00f3c00f3bcf3cf303c00f000003c00f03cf3c0300000ff03f03ff0ffbfffff303fc00003ffc0ff0c7fcffff
  | 5, 12 => 0x3f36ccdb8fb200003cc3cf300000ff03f03ff00c030c30003c0000000f0000000003cf0e3030f0e00c3c00f3bcb3cf3e0038f0e0003c00f3803000000000ccd80000cccb40032c803336ccd80032cccb72a8000fccc93324734dfffffffffff
  | 5, 13 => 0xfffffccdbfff2ffffffffffffc000fffc0000ffffc03fffcfc00000000000ffffc00000000000ff03f03ff0ffff3ff0303c00c0000f3000c03ce3cf303336ccdb8cb2cccb72ab2cafffff00e00f000f03c0c00f0ffffffffc0000ffffc003ffc
  | 5, 14 => 0xfffff00000fc00f03c0c00fc1ffff0f1fffffff0c7ffc30f00000fffff03ff0fc3f3ffffffc38fffc0f3c00fffcf3cf303336ff03f03f0000000000003336ffdb8cb2ffff72abffe00000ff03f03ffffc7f3ff0f03f36fcdb8fbeccfb7efbefb
  | 5, 15 => 0x3336ffc3fc3ffcff7fbffc3ffc38fffc0f3cffffc003ffce3c00f0e00f0000f38003cf003fc000000000ffcb7fc000003336ccdb8cb2fcff7fbffcb03fff0003ffc0ff003ffffff03c000003ff00ff003fc3ffffc000fffc0000ffcb4003ffc
  | 6, 0 => 0xfc000fffc0000ccfbc003ef803fff0003ffffcccb7ffc003fc000fffc0000ffffc003ffffccc90024034033348d54d35fc00000000000ff000003ffcfccc900000000030080400000000000fc0fc0000000000fcfc000fffc0000ffffc30fffc
  | 6, 1 => 0xccd8000000cb4000000fc00033240000ff348003ffcfffff000000003334bffc000fc0093324000d00ffc03c00003ff0c0c3fff0ffc33fe3fff0000000000000ff003c03fff00000ff03f03ff3fcbf7ff3703fff0003ffff00003ffffff
  | 6, 2 => 0xfc000332400000034800000000000ccdb8cb2000000032ca1c3c70003f0c0ff0c430c30cfffffff03ffff00000000000fffff0003ffc0fffffffc000fc0093324000d000000000000333600000000f0fc3f3c00000000fcd8003cccfb7c33ecb
  | 6, 3 => 0x3ff6ccdbffc0ffcb7febfff03336ccdb8cb2000030830c203336ffff8cb2cccb72abffe1c0070f1c0003000c400c00003fc00003ffc0ff003fc3cf300036ccdb8032c0cb722b20200000ffffffff00000003fff03fffccdbffffcccb72ab2ca
  | 6, 4 => 0x3ff6ffdbfff2ffff7febffffffc0ffffffc0ff003fc3fffffffff000003cffffffffc0303336ccdbfcbfcccb7fbf2cb00000fffc0000cccb4003ffcfffff00fc0fc0000380c00f0fffff00000000ffffff3c0000333600d80c8000000000000
  | 6, 5 => 0xf0e00f3c00f3bcf3cf3fffffffffffffffcb7febfff033f6ccdbfcf2ffcb73ab3ce03ff6ffdbfffffffc3ffffff00000ccdbf032ffcb7f2bfff03336ffdbfcbf00f33cb3cc3e3c38f0000f3c00f3bcf3cf3e3c38f0fc0ffc00f3bcf3cff
  | 6, 6 => 0xfccc93324734d30340d14d0103336ffdbfcbfcccb72abfcb0003f0000003f0000003c000fffffffffffff00000003fff00000ffffffff00000000000e3c3efcf80f3e00fbfcfbcf303fc0ccdbfff2ffcb7febfff03fffccdb8cb2cccb7fff2ca
  | 6, 7 => 0x3324734d00000000d35e3c00f0e00f0000003cc3cf3e3c38ff03f03ff0ffbffff03fffff00000000ccfbfef800000000ff03f03ff0fc3f3ff0303fc00003ffc000000003cf000000f000003c00f03c33cf300336ccdb80b2cccb4228208
  | 6, 8 => 0x3336ffdbfcbffcff7fbff0300000ccd80000ffcb40032c8fffff00000000fffffffc00003fc00003ffc0ff003f03ffffffc0ffffffff000000000000333600038cb2000032a8002e3ff8f0e3fffcff003fc3ffffffffffffffff00ffc03c000
  | 6, 9 => 0x3336fcdb8cbe0000000000000000ff03f03f00000003f03033360003fc80fcff7fbffcb03fffffffffff000000c3ffffffff00000000fffffcf0000fc00900000000003480140000000000000000ff003fc3fff03fc00003ffc0ff003ffffff
  | 6, 10 => 0xfc3c7fffff0c3ff0c430c30cfc03f00fc00000003c000000fffff00000000fffffffc00003f36ccdb8fb2ffcb7eebfffe3c38f0e00f3c00f3bc33cf303fc00003ffc0ff003fc3fff03336ccdb8cb2ff000003ffc03336ffffffff00000000000
  | 6, 11 => 0x3336ffffffffcccb72ab2ca03fc70003ffc3ff003fcffff03336ffdbfcbffcfc3fbffcbfccc93324034d0334805403403336ccdb8cb2ffcf73af3ce00000ffffffffff0c430ffff0333600000000ccfb7eb800003336000000000c034080000
  | 6, 12 => 0xf0e00f3c00000003cf3fffffccd80000ffffffff2c8fffff00000000fffc3ffc00003336ccdbffffcccb72ab2cb03336cc038032cccb72a8000fffff00000000f0ffbffc000e3ff8f0e3fffc00f3bcf3cf303336ffffffff00000003fff
  | 6, 13 => 0xfccc93324734d33348d54000fffffffffffff000000c0000fc0093324734d00348014d35fffc03327ffc0ff34bfc3fffe3c38f0e00f3c00f3bcf3cf3fccc90024734d03008d5403500000ccdb8cb2cccb40032cae3c38ffffffff00f3bcf3fff
  | 6, 14 => 0xfffc90003ffc0ff34bfd7ffffffc90027ffc0ff00bfc3fff1c3c70fffffc3ff0c430c3fcffffff0e3fffc0000000000003c000000000000003cc3c0300000ff03f03ff0fc3f3fffffccc90324734133048144134fffff00000fc0fffffffc000
  | 6, 15 => 0x3336ccdb8cb2ffcb72ab2cafc03ffffc003f00ffc00000003fffccdbfffffffffffffff00000ccdb8032cccb40032c8e3fc0f0e3ffc0fff3bfc3ffffc000f0e00000ffffc003ffc0333600000000fcff72a8000fc000fffc0000fff38003ffc
  | 7, 0 => 0xe3c38fcf80f3cccfbfcf3efbfffff00000000ffffffffffc00000ff03f03f00fc003c000fffffffffffc00000000000003fc0ff03ffff0000000000003c3800000f3c00f3bcf3cf303030ffd80c3cfcff7cb3fcbfccc93020030c33348d54c31
  | 7, 1 => 0xfc00033240000ffffc003ffc03fc00003ffc0ff003fc32ca03ff6cc03fff2ffcb7febfff1ffff0f1fffc3ff0c43cc30ce0000f000003c00f3bc33c03fffc0ffffffc0ffffc003ffcfc03ffffc003f00f380300000333600000000ffcb72a8000
  | 7, 2 => 0xffcc933247f4d3334bdd7df7fc000fffc003cfffffc33fffe3c3800000f0000f3bcf00001c3c70f1ff0c3ff0c430c00003fc00003ffc0ff003fc3ffc03336ff03fcbffcff7fbffcbfc000ff240000f3fc8003f3400000000000000f03c0c00fc
  | 7, 3 => 0xe3c38f0e00f3cfffffffffff000000000000000f3bcf3cf300000fffffffff0fc3f3ffff00000ff03f03f00000003f03ffffffffc0000fffffffc00003336ccdb8cb2cccb72abffffc0003324700d33348d14d3500000ff03f03ff0fc3ffff03
  | 7, 4 => 0xfc009ff27f03ff0fcbf3ff03fc000fffc0000f0fc0003f0000000fcd80000ccfb4003ec803fff0003ffff00fffffc003fc038fffc003c00ffc03000003336c0c00c3000c330a30c2000000f1ff0c30000000030c03fc000000f00ff003fc3fff
  | 7, 5 => 0x1c3ff0f1ff0ffff0c433c30cff336ffff8cb2000000000000000000000000fcff400000003fffffffffff00003ffffffffffff0e00f3cfffffffc000000000000000000003ffc00303336ccdb8cb2cfcbf2eb2fe00000fffc003f00000000000
  | 7, 6 => 0xfffffffffff03fff0003ffff00003ffc000fc03ffffc003f00ffc03c000e3c38f0e00f3c00f3bcf3cf000000ff03f03f00003f3c003000000f1ff0c3ff0c430c30c03fc00003ffc0fffc3ffffff03ff6ccdbfff2ffcb4003ffc
  | 7, 7 => 0xfc3fffffff0ff00ffc33c000003c00f03f0c3ff0c030c30cfffff00000000fffffffc30c03ff6ccdb8cb2ffcb7febffe00000ccd80000fcff7f3f2c8ffffffffc0f3c000000000000333600000000cccb400000003fc00003ffc0f0003f03f03
  | 7, 8 => 0x3336ffdbf03ffcff7fbffcb00000ccd80000fccb4003fc803fc00003ffc0ff003fc3f0303336ccdb8cb2000000032caffffffffc003ffffffffc000fc03f0000000000ffc03c000fc3ff0ffff0c3ff0fc30c30c03fff0003ffff00003cf0003
  | 7, 9 => 0xfffffffffffffff0c430c30c1c3c70f1ff0c300000000000fffff0000000000f380000001c3c7ffffffffff0c430ffffff33fffff8cbfccfff2bf2caffc38f0e00f3c00f3bcf3cf3ffc3ff0fc0f3c00f3fcf3cf303336ffdbfcbff0ff3fbffc3
  | 7, 10 => 0x3ffc000000003fff03336000000000000000000000000ccd80000cccb72ab2ca03ff6c0c00f30ffcb7febcf300000ccd80000fcff40032c80333600000000fccb7fa800003336ccdb8cb2f0fc3f3c0000000000000000ffffff3ffff
  | 7, 11 => 0x3f03ff0fc3f3c003ffffffffffffffcff7fbffcb03336ffdb8cbfccff72bf2ca03336ffff8cbfcccb72ab2cafffc00003ffc0ffffffc3fff0333600000000cccb72ab2ca1c3c70f03f003ff0c430c30003fc0ffffffffff003fc3fff
  | 7, 12 => 0x3f36ccdbffb2fccb7febffbfffff00000000fffffffffff0000000000000fffffffc000033f7ccdbfcf3cccb73af2ca000000003ffff00000000003fccc93324734d33348000d34fccc03324734033348d40d3500000fffff03f00000003fff
  | 7, 13 => 0xff300ffff8c80fffff283ffefc03ffffc003fffffc33c30cfccc9ff03f03ff3fcbf7ff03ffc38ffffff3f00000000000fccc900000000fffffffc00003c0000000f0000f03cf3cf303fff0003ffff0000000000003ff6fcdbfffefffb7ffbfff
  | 7, 14 => 0xe3f3eccdb8cb2ccfbfefb2cae3c38f0e3ff3cf0f3bff3ff3e3f3e00000000ccfbfef8000e3f38f0e38fbcccf3bef3efbfffffffffffffcccb72a8000e3c38ffe3ff3f00f3bcf3cf3fffffccdb8cb200000000000e00000000000000f38000000
  | 7, 15 => 0xfffffffffffff00f03c33c03fffff000000000f03c0c000003030ffc3fc3ff0ff3fbffc3ffff8fffffffcfffffff3fffe3c38ffe3ff3ff0fc3f3ff03ffffffcfb8fbeffffffffefbe3f3ef0e00f3cccfbfefbcf3e3ff8ffe3ffffffffbffffff
  | 8, 0 => 0xfffc0fffc0000ffffffc3ffc03fc0ff03f03ffffc3ffff03e3336fcfb8cb2ccfbf2abefae0c083020030c00308c50c31ffffffffffffffffff2abffefffffffffffffccfbfefbefbffc38f0e00f3cfffffcf3cf3e0000ffe00000f0ff8003ff0
  | 8, 1 => 0xfffff00038c80ffffffff2cae3f3efcfb8fbecccb72ab2cafffffff03f03ff0fc3f3ff03e0000fcf80000ccfbc003ef8ffffff0e3fffcffffffffffffffffff03fffffffffffffff03fc0ff03ffffff003fc3fff03fc000000fc00f0000c00fc
  | 8, 2 => 0xfffffffff8cb2ffffffffffeff336ccdb8cb2fffff2ab2cafffffff03f03ffffffffc000fc000f0e00000ffffc003cf0ffffffffffffffffffffff03ffffffffffffffffffffffff0000000000000ff000000000e3c3800e00f00000380c00f0
  | 8, 3 => 0xe3f3efcfb8fbe00000000000e3c38ffe00f3cf0ffbcf3ff3ffc38ffffff3ffffffffffffff33600000000fffff2a8000fffffccdb8cb2fffffffc000fffff00000000f0fc3f3c000ffffffffc0f3cfffffffffffe3c38f0e00f3cf0ffbfffcf3
  | 8, 4 => 0xffffffffffffffffffcf3fffffc3800000000fffffcf0000fffffc0c00c30ffffffff0c2ffffffffffffff0ffbfffff3ffffffffffffff0fc0003f00e3ff800000000fff3bff0000e3030f0e00c3000f3b0a3cf2fc00000fc00000f03c0000fc
  | 8, 5 => 0xfffffffffffc0fffffffffff00cc00000734033000d40d35e3c38f0e0000000f3bcf3cf0ff336ffff8cb2ffffc003ffcfffff0003f000fffffffff03ff336fffc0000fffff2abffcfc000ccd80000ffffc0032c8fffffffffffffffffffff2ca
  | 8, 6 => 0xfffffffffffff00c330a30c2ffc38fffc0000fffffcf3ffcfc0000000000000000000000fffc0fffffffffffffffffffe3c38f0e00f3c00f03c33c03fffffff000000fffffffff0003fc000000f00ff003fc3cf3ffffffffffffffff3bff3fff
  | 8, 7 => 0xfff3effff8fbefffffefbfffe3c38fce38f3ec0fbbefbef3fffffffffffffffffff3fffffc000fffc0000cccb40032c803fc0ff03fffff0fc3f3ff03fffffffffffffcc0032832caff030fffc0c30fffff0a3ffe03fc00003f000ff003fc3f03
  | 8, 8 => 0x3300ff03fcbffcfc3fbffcbe3c38f0e00f3c00c330a30c2fffffccdb8cb2cccb72ab2caffffffffffffffffc3ffffffffffffffffffff0fc3f3c000fffffff03f03f00000000000fffc000000000ffffffc0000fffffffffffffffffffffffc
  | 8, 9 => 0xfffff00000000cccb72a8000ffffffffffffff0003f03f03e3c380000000000000000000ffffff0e00000ffffffffcf0fffffffe3ff3fffffffffff3000003300700d30340d14d01e3c38ffe3ff3f00000000000fc000ff000000ffffc003f00
  | 8, 10 => 0x3fc0cc03fff2ffc83febffffffffcc038032ffffffff202e3f3efcfb8fbe00f3bcf3cf3e3c38c0c00c3000f3bcf30c203c000003ff00f0003fc3ff3fffffffffffffc0c8322b20203fc00000000000000000000e3ff8f0e00f3cfff3bff3cf3
  | 8, 11 => 0xe0000f0e0000000000000000ff336ffff8cb2cccb72ab2cafffffffffffffffffffffcf3fffffffffffffffffffc3fffffffffffff03ffffffffffff03fc0ff03ffc0fffc3fc3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6f77fffdbfdbffcff7fbffcbfffffffffffffaaae6b3ebaf92a80556d2ac0ff5194c3ffcfffffffffffffaaae6b3ebaffffffaa92402bfffffffd450b6aa4ddfd2ac0ffdbd4c3ffc83c0050609f145551bcc3cf3fffffffffffffaaae6b3ebaf
  | 0, 1 => 0xfeaa4fffd2ac0aaae4002bac4955bff03f53ff0fc3f3ff034955b2202d53f00242b3c003feaa4fffd2ac0ffffd4c3ffc93fc0556fffd4ff51bfc3fffe3c38f0e09f3c55f3bcf3cf3e3c38f0e09f3c55f3bcf3cf3f2aa0f5ed2ac0fff394c3ffc
  | 0, 2 => 0x6e224ffd92880fcff5483fc8fffffaa92402bfffffffd450a3c20d0e09f1455d3bcc3cf3b6aa4ddfd2ac0ffdbd4c3ffc93fc0556fffd4ff51bfc3ffffffffaa92402baaae6b3c000ffffffffffffffffffffffffe3c38f0e09f3c55f3bcf3cf3
  | 0, 3 => 0x6f77fffdbfdbff8fe7f3ff8b93e80556dbfd4ff51bcc3fffb7ff688924022ffdbffe945093fc000024000ff51bfc1450b6aa4ddfd2ac0ffdbd4c3ffcfffffffffffffaaae6b3ebaffffffaa92402bfffffffd45093fc0556fffd4ff51bfc3fff
  | 0, 4 => 0xe3c38a080002855f3bcf1450b6aa4ddfd2ac0ffdbd4c3ffc6f77fff93f53ffcff7fbff436c03faa90002b00ae403c000b6aa4ddfd2ac0aa8a4002bac1c3c70f1f60c3aa0c430c30cfffffffffffffffffffffffffeaa4fffd2ac0ffffd4c3ffc
  | 0, 5 => 0xb6aa4ddfd2ac0ffdbd4c3ffceff7ffffbffbffdffffffffbb7fe4ddffffd4aa8a6b02baf4955bff03f53fa0ac2b3eb036f77fffdbfdbffcff7fbffcbffffffffffffffffffffffff6f77fffdbfdbfa8ae6b3eb8b6f77ffad2dd3ffcff7fbfcc3
  | 0, 6 => 0x6f77faa92402bfcff7fbd440e3c38f080953c55f3bcf3c53a3c30d0e09f3455d3bce3cf3e3c20f0e09f1455f3bcc3cf3b6aa4ddfd2ac0ffdbd4c3ffcfffffffffffffaaae6b3ebaffffffffffffffaaae6b3ebaf93fc0556fffd4aa002b02baf
  | 0, 7 => 0x93e80556dbfd4ff51bcc3fffe2820f0e00a0055f394c3cf00000000000000555194c1450fffffaa92402bfffffffd450b7ff6ddfffff6aa8a6b2abaffffffaa92402bfffffffd450feaa4fffd2ac0ffffd4c3ffc908800024024003008040034
  | 0, 8 => 0x6f77fffdbfdbffcff7fbffcb6f77fffdbfdbffcff7fbffcb6f77fffdbfdbfecef7bbfbcb00000556dbfd400000002bafa7e24dcf99f94dddbfcc3efba3c30d0e09f3455d3bce3cf30155b0002d53f00002b3c003e3c38f0e09f3c55f3bcf3cf3
  | 0, 9 => 0xe3c38f0c09d3c55f3bcf3cd3fffffaa92402bfffffffd4507c3ffaf9f60ebaaae433c30cb7ff688924022ffdbffe94506d57faa92d53f00ae6b3c003b6aa400fc0ac00f03c0c00fceff7faa92402bfdfffffd45063438f0c09d3c54f33cb3cc3
  | 0, 10 => 0x4955bff03f53ff5fdbffff536f77faa92402bfdfffffd450b7fe4ddffffd4eecb7b83befffffffffffffffffffffffffb6aa4ddfd2ac0ffdbd4c3ffc4955b2202d53f00242b3c003b7ff6ddfffff6ffdbffebfff0000000000000555194c1450
  | 0, 11 => 0x27336ccdb8cb2cccb72ab2cad8cc93324734d33348d54d358fc075a709f17555dfccfcf3efc3ffaf09f3f55fffcffcf3feaa4fffd2ac0ffffd4c3ffc27336ccdb8cb2cccb72ab2cafffffffff6aebffffffffffcfeaa4aa900000ffffd4c1450
  | 0, 12 => 0xb7ff6ddfffff6aa8a6b2abafeff7ffffbffbffdffffffffbebd7baa82402bf5ffbffd45041418f000953c50f03c33c032733688920022cccb72a9040e3c38f0e09f3c55f3bcf3cf393fc0556fffd4ff51bfc3fff4955bff03f53ff0fc3f3ff03
  | 0, 13 => 0x6f77fffdbfdbfecef7bbfbcbffffffffffffffffffffffffdbfdbff6ffffffffdbffffff015405503f514f0503f03f03b7fe4ddffffd4ffdbffc3fff1c3c75a72df17aa0c430e8a3ebc39f2e09f3d55f7bcf7cf348000ff012000f0fc1403f00
  | 0, 14 => 0x6f764ffdbfd94fcff7f83fcbffffffffffffffffffffffffffffffffffffffffffffffff83f00546b9f94dd51bec3efb6f77fffdbfdbfecef7bbfbcbfffffffffffffaaae6b3ebaf4955bff03f53ff0fc3f3ff03b7ff6ddfffff6ffdbffebfff
  | 0, 15 => 0xe3c38f0e09f3c55f3bcf3cf3000000000000000000000000b7ff6ddfffff6ffdbffebfff93fc0556fffd4ff51bfc3fffb6aa4ddfd2ac0ffdbd4c3ffc9088000240240020000000244955bff03f53ff0fc3f3ff03b7eb4ddfdbff4ffdbfce3fff
  | 1, 0 => 0x27336ccdb8cb2888a622a28adbfdbff6ffffffffdbffffff6f77fffdbfdbffcff7fbffcb93fc000024000ff51bfc14506f77fffdbfdbfa8ae6b3eb8bfffffffffffffeeef7bbfbefffffffffffffffffffffffff00000556dbfd400000002baf
  | 1, 1 => 0xfeaa4fffd2ac0ffffd4c3ffc6f77fff93f53ffcff7fbff4300000556dbfd4555194c3fffb7ff6d8f2df36ffdbffebcf36f77fffdbfdbffcff7fbffcb03740554bfd94fc513f83fcb6f77faa92402bfcff7fbd440dbfdbff6fffffaaac2b3ebaf
  | 1, 2 => 0x93fc0556fffd4ff51bfc3fffdbfdbff6ffffffffdbffffffb6aa4ddfd2ac0ffdbd4c3ffcfffffffffffffaaae6b3ebaf26224ccd90880888a4002288fffffff93f53ffffffffff534955baa02402bf0fc3f3d400fffffaa92402bfffffffd450
  | 1, 3 => 0xfeaa4fffd2ac0ffffd4c3ffcfffffaa92402bfffffffd4506f77fffdbfdbff8fe7f3ff8bffebcfffdbffcaaae6832bafb6aa4ddfd2ac0ffdbd4c3ffcfeaa4fffd2ac0ffffd4c3ffc4955bfa02d53ff0fc3f3fc032733688920022888a6228000
  | 1, 4 => 0xffffffffffffffafe7f3ffaffffffaa92402bfffffffd450e3c38f0e09f3c00a228328a3b7ff6ddfffff6ffdbffebfff91992cc278672c3c8b26b236ffffffffffffffffffffffff26224ccd90880cccb50832c86f77ffffffffffcff7fbffef
  | 1, 5 => 0xfeaa4fffd2ac0aaae4002bacb6aa4ddfd2ac0ffdbd4c3ffcb7fb6ddffbff6ffdbfeebfff4b309664b8c99cc6532972cab7eb4ddfdbff4ffdbfce3fff4955bff03f53ff0fc3f3ff0327234ccd98cb0cccb70a32ca1d69c0f1db5fcaa0c683030f
  | 1, 6 => 0x27336c8d28c32cccb72ab0c2fffe4ffffffd4ffffffc3fffe3c38f0e09f3c55f3bcf3cf3b7ff6ccdbccb2ffdbffeb6da6f77fffdbfdbffcff7fbffcbe3c38f0c09d3c55f3bcf3cd3b7fe4ddffffd4ffdbffc3fff27336ccdb8cb2888a622a28a
  | 1, 7 => 0xffebcfffdbffcfffffcf3fff27336ccdb8cb2cccb72ab2cafffffaa92402bfffffffd450f3ff8f5effffcfff3bff3ffffeaa4fffd2ac0ffffd4c3ffcfffffaa92402bfffffffd450ffffffaf2df3fffffffffcf3fffffaa92402bfffffffd450
  | 1, 8 => 0x155b0002d53f00002b3c003ffffffffffffffffffffffff6e224ffd92880ecef5083bc86f77fffdbfdbffdfffffffdbffffffffffffffffffffffff27234ccd98cb0cccb70a32caffffffaf2df3fffffffffcf36e224ff912000fcff5483f40
  | 1, 9 => 0x4955bff03f53ff0fc3f3ff0303740554bfd94fc513f83fcbfeabffffd2aebffffd4ffffcb6aa455fd2ac0ff53d4c3ffc27224ccd98c90cccb70832ca6c03faa90002b55ffd4fd4504800922000009557594d54504955baa6e4aebf0fc3f3d4ac
  | 1, 10 => 0xffffffffffffffafe7f3ffaffffffffffffffaaae6b3ebaf103c0050f60c0aa00030030cb6aa400fc0ac00a0240000acb6aa4ddfd2ac0ffdbd4c3ffcffffffffffffffffffffffffffffffffffffffffffffffffb7ff6ddfffff6fada7f2bfaf
  | 1, 11 => 0xfeaa4fffd2ac0ffffd4c3ffca7c36d8f09f3655dbfcebcf393b80556faed0ff51b6c3ffe6f336ffdbacb2fcff76abfcae3c38f0e09f3c55f3bcf3cf3fffffffffffffaaae6b3ebafc3c18f0609f3c55f1bcf3cf3ffffffffffffffffffffffff
  | 1, 12 => 0x6f77fffdbfdbffcff7fbffcb91ddb0026d77f0300ab7c03727764dddbfd94fcdb7f83fcbfeaa4fffd2ac0ffffd4c3ffcb7bb6ddff2ae2ffdbf6ebffcb6aa400fc0ac05f53d4c14fc00000556dbfd4555194c3fff255645593f514f0527f03f03
  | 1, 13 => 0xe3c38f0e09f3c55f3bcf3cf3ffffffffffffffffffffffff6f77fff93f53fa8ae6b3eb036f77fffdbfdbffcff7fbffcbfffe4ffffffd4aaae6b02baf2733699b63366cccb72a9965a6a24dcf90a80dddbd4c3ef84955bff03f53ff0fc3f3ff03
  | 1, 14 => 0xfffffff93f53ffffffffff536f77feedbccbbfcff7fbf6cafffffff93f53ffffffffff53e3c38f0e09f3c55f3bcf3cf36f77fffdbfdbffcff7fbffcbf6aa4fdfd2ac0fffbd4c3ffcebd7bffe3ff3ff5ffbfffff36f77fffdbfdbffcff7fbffcb
  | 1, 15 => 0x1552dd03f536f0d83f2bf03daa80ff6d2ac0fffd94c3ffc0155b556f6aeb00002b3ebacb7ff6dd93f536ffdbffebf53fffffffff6aebaaae6b3ebac0000000000000555194c1450908800024024013108440434fffffffffffffaaae6b3ebaf
  | 2, 0 => 0x556dbfd400000002baf4955b2202d53f00242b3c003e2963f0e24a0355f397cfcf0b6aa4ddfd2ac0ffdbd4c3ffc0000000000000555194c1450fffffaa92402bfffffffd450fffffaa92402bfffffffd450fffffffffffffaaae6b3ebaf
  | 2, 1 => 0xb6aa4ddfd2ac0ffdbd4c3ffcffffffaf2df3fffffffffcf383c00000000005551bcc145027324ccdb8c90cccb72832cae3c38f0e09f3c55f3bcf3cf34955bff03f53ff0fc3f3ff0303300444b8c90cc4132832cab7ff6ddfffff6eecb7babbef
  | 2, 2 => 0xdd012000f0d81403f004955bff03f53fa0ac2b3eb03ffffffaf2df3faaae6b3e8a3e3c38f0e09f3c55f3bcf3cf36e224ffd92880f8fe5403f88a7e24dcf99f94dddbfcc3efbfffffaa92402bfffffffd450b7ff6ddfffff6eecb7babbef
  | 2, 3 => 0x9088000240240575194c14746f77fffdbfdbffdfffffffdb00000000000000000000000048000ff012000f0fc1403f00feaa4aa909514ffffd4c145327336ccdb8cb2999ae66a69a6f77fffdbfdbffcff7fbffcbf7ebcfdfdbffcfffbfcf3fff
  | 2, 4 => 0xebd7bffe3ff3ff5ffbfffff3b6aa4ddfd2ac0ffdbd4c3ffc6c17faa92402b00ae433c000eff7faa92402bfdfffffd450ffea4fffdbfd4fffffcc3ffffffffffdbfdbffffffffffdbb7bb6ddffaef2aa8a622abaeb7ff6ddfffff6ffdbffebfff
  | 2, 5 => 0x6f77fffdbfdbffcff7fbffcb015400002d51400002b000039088000240240070180c00746c03faa90002b00ae403c000d9ddb3326f77f3334af7cd374955bff03f53ff0fc3f3ff03ffffffffffffffffffffffffb7ff6ddfffff6ffdbffebfff
  | 2, 6 => 0xb7ff6ddfffff6ffdbffebfffe3c38f0e09f3c00a228328a36c03ffffdbfff00ae403ebaf93fc0556fffd4ff51bfc3fff5569cf01c95fc5af07c33c0fffffffffffffffffffffffffb6aa4ddfd2ac0ffdbd4c3ffc0000000000000555194c1450
  | 2, 7 => 0x93fc0556fffd4aa002b02baf143c60d1f60c2aa08430830c6f77fffdbfdbffcff7fbffcbfeaa4fffd2ac0ffffd4c3ffc48009220000090024001400093fc0556fffd4ff51bfc3fff90880002402400300804003493fc0556fffd4ff51bfc3fff
  | 2, 8 => 0xcbc0972609f1d5575bcd7cf327336cc938432cccb72ab242e3c38a58d20e855f3bcf175c1c3c70f1f60c3ff5dd7cd75c3b0f1c3c4ec7166c731a71c627336ccdb8cb2cccb72ab2ca6f77ffad2dd3ffcff7fbfcc393fc0556fffd4ff51bfc3fff
  | 2, 9 => 0xffffffffffffffffffffffff703f8a58f60e8aaa2033030c343f68d9f60e2aa8a432830c480092200000900240014000f6aa4fdfd2ac0fffbd4c3ffc4801b2200002b0024003c0006d564aa92d51400ae6b00003fffffaa92402bfffffffd450
  | 2, 10 => 0xfffffff93f53ffffffffff53f7ebcfdfdbffcfffbfcf3fffa2820d0e00a0055d394c3cf04955bff03f53fa5adabfeb53fffffffdbfdbffffffffffdb6d57fff93f53ff0fe7f3ff036f77fffdbfdbffcff7fbffcb2733688920022cccb72a9040
  | 2, 11 => 0x63438f0c09d3c54f33cb3cc3ffffffffffffffeff7fbffef4955bff03f53fe0ec3b3fb03a3c30d0e09f3455d3bce3cf36f77ffedbddbffcff7fbfecbe3c30f0e09f3455f3bce3cf34955b2202d53f00242b3c0035c3cf2f1f60cbaa2c431c30c
  | 2, 12 => 0x27336ccdb8cb2cccb72ab2caffffffaf2df3fffffffffcf3ffffffffffffffafe7f3ffafb7fe4ddffffd4ffdbffc3ffffffffaa92402baaae6b3c000fffffffff6aebffffffffffcb6aa488900000ffdbd4c1450eff7faa92402bfdfffffd450
  | 2, 13 => 0xb7ff6ddfffff6ffdbffebfffe3c38f0e09f3c55f3bcf3cf34955bfa02d53ff0fc3f3fc03ffffffffffffffeff7fbffef6c03ffffdbfff00ae403ebaf93fc0556fffd4ee413b83bef92a9b556d2aebff5194ffffca3c30d0e09f3455d3bce3cf3
  | 2, 14 => 0x155b0002d53f5551bffd4532622488900000cccb5081040fffffaa92402bfffffffd4506c03faa90002b55ffd4fd450fffe4ffffffd4ffffffc3fff6f77fffdbfdbffcff7fbffcbffebcfffdbffcfffffcf3ffffffffffffffffeeef7bbfbef
  | 2, 15 => 0x2777f8892402bcccb7bbd04083c0050609f145551bcc3cf32666dccd9598dcccb59972c9ffffffffffffffafe7f3ffaf6f77fff93f53fecef7bbfb43a7f36d8f29f36dddbfeebcf390880006c0ac0030080400bcfeaa4fffd2ac0ffffd4c3ffc
  | 3, 0 => 0xb7bb6ddffaef2ffdbf6ebffee3c38f0e09f3c55f3bcf3cf36f77fffdbfdbffcff7fbffcb6c024aa90000000ae40000002777fccdbddbfcccb7bbf2cbb7ff6ddfffff6ffdbffebfff2403688900022008a40280004955bff03f53ff5fdbffff53
  | 3, 1 => 0x27336ccdb8cb2cccb72ab2cab7bb6ccff8ef2cfcbf2eb2fe2773eccdb9dbecccb7abb2cb240240090000000024000000ffea4fffdbfd4fffffcc3fffe3c38f0e09f3c55f3bcf3cf3fffffffdbfdbffffffffffdbb6aa400fc0ac00e0340800ec
  | 3, 2 => 0xb7ff6dddbfdb6ffdbffebfdbffffffffffffffffffffffffffffffffffffffffffffffffd9ddbff27f77ff3fcbf7ff3726224ccd90880dddbd4c36d86f77feedbccbba8ae6b3e28a1c3c70f1f60c3aa0c430c30cd8880776d2ac033348442fbc
  | 3, 3 => 0xdbfdbaa02402bfffdbffd450fffffffffffffeeef7bbfbef27336ccdb8cb2cccb72ab2ca27336ccff8ef2cccb72ab2eedbfc9776fffddff75bfd7fff27776dd93f536fcdb7fabf43fffffaa92402bfffffffd450fffffeedbccbbffffffff6da
  | 3, 4 => 0xa7f36ccdb8cb2dddbfeeb6dab7ff6ddfffff6ffdbffebfff27336ccdb08a2cccb72ab2c8ffffffffffffffffffffffff27336ddffbff6cccb72abbefa7f36dcfb9fb6dddbfeebefbe7f3efcfb9fbeddfbfefbefb23030c0c08c3044c330a30c2
  | 3, 5 => 0xdbfc922024009ff75bfd5450b7ff6ddfffff6ffdbffebfff6f77fffdbfdbffcff7fbffcbffffffffffffffffffffffffe3c38f5edbffc55f3bcf3fffe3c38f0e09f3c55f3bcf3cf32777fccdbddbf888a6b3e28be3c38f0e09f3c55f3bcf3cf3
  | 3, 6 => 0x1c3c70f1f60c3aa0c430c30ca7f36dcfb9fb6888a6a2aaaba7b36dcfb8eb2dddbf6ebefad8cc9776dffdd33348d56fbf4955bfa02d53ff0fc3f3fc0327736dcdb9db6dcdb7eabecb27336ddffbff6cccb72abbef93e80556dbfd4ff51bcc3fff
  | 3, 7 => 0x3f3f7cfdfecf3eecf73af3ce043060c1b00828808420820827776dddbfdb6fcdb7fabfcb27336ccdb8cb2dddbf6eb6da93fc0556f6ac0ff51bfc3ffcb7ff6ddfffff6ffdbffebfffeff7ffffbffbffdffffffffba7f3688920022dddbfee9450
  | 3, 8 => 0x6c03faa90002b00ae403c000b6aa400fc0ac00f03c0c00fc27776ccdbddb6cccb7bab2cb6f336ffdbacb2a8ae622ab8a6d57fff93f53ff0fe7f3ff034801baa00002b00ac003c000480092200000900240014000ebd7bffe3ff3ff5ffbfffff3
  | 3, 9 => 0x93fc0556fffd4ff51bfc3fffc3c00f0609f1455f1bcc3cf3e3c38f0e09f3c55f3bcf3cf327036c8d08c3244cb70ab0c2cbd5bff63ff3ff5fdbfffff3014005000951450503c03c03e3d7bf0e2df3f55f3bfffcf3014180000953c00002830003
  | 3, 10 => 0x6c03faa90002b00ae403c000fffffffffffffaaae6b3ebaf908800024024002000000024fffffffff6aebffffffffffcffbb6ffffaef2fffff6ebffe6f77fff93f53fecef7bbfb43ffffffffffffffffffffffff6f77fffdb68abfcff7fbffc8
  | 3, 11 => 0x6f77fffdbfdbffcff7fbffcb90880556dbfd403008042bbffffffffffffffaaae6b3ebaf1c3c70f1f60c3aa0c430c30cfeaa4fffd2ac0ffffd4c3ffc6f77faa92402becef7bbd0409088000240240575194c1474b7fe455ffffd4ff53ffc3fff
  | 3, 12 => 0xd8cc9776dffdd22240916bafb7ff6ccdbccb2ffdbffeb6da6773efcdb9dbedcfb7ebbecb93fc0556fffd4ff51bfc3fff4955bff03f53ff5fdbffff53fffffaa92402bfffffffd4506f77fffdbfdbffcff7fbffcb0155b0002d53f00002b3c003
  | 3, 13 => 0x155b0002d53f00002b3c003d9ddbff27f77fa2ac2b3eb2783c0050609f145551bcc3cf36d57fff93f53ff0fe7f3ff036773ef892953edcfb7ebbc43b7ff6ddfffff6ffdbffebfff0300040408c10444130830c2ffffffaf2df3faaae6b3e8a3
  | 3, 14 => 0xffffffffffffffffffffffff83c0050609f14000028028a327336ccdb8cb2888a622a28a27336ccdb8cb2dddbf6eb6da00000556dbfd400000002baf4955bff03f53fe0ec3b3fb0341418f000953c55f1bcf3c534955bff03f53ff0fc3f3ff03
  | 3, 15 => 0x155b0002d53f00002b3c003d8c883324334c33348c50d35feaa4fffd2ac0ffffd4c3ffc27336ddffbff6dddbf6ebfff000000000000050501401400e3c38f080953c55f3bcf3c53b7ff6ddfffff6ffdbffebfff01112cc038432c0c8322b202
  | 4, 0 => 0xd88802200000033348440410b7ff4ddfffff4ffdbffe3fff2622400d808800c0340800c8d8cc93324734d22240914925f7ebcf0fc9ffc5ff3fcf3cff00000000000000000000000090880006c0ac0030080400bcfffffffdbfdbffffffffffdb
  | 4, 1 => 0xe3c38f0e09f3c55f3bcf3cf39088011243344030080409352733688920022dddbf6e9450b6aa400fc0ac00f03c0c00fc000000000000044411081040feaa4fffd2ac0ffffd4c3ffcffffffffffffffffffffffff1c3c70f1f60c3aa0c430c30c
  | 4, 2 => 0x26224ccd90880cccb50832c8e3c38f0e09f3c55f3bcf3cf36f77fffdbfdbffdfffffffdbb7ff6dcfbdfb6ffdbffebefb180c10304604122040104104d8cc93300710d33348d54d11cbd5bff63ff3ff5fdbfffff327776dddbfdb6a88a6b2ab8b
  | 4, 3 => 0xb7ff6ddfffff6ffdbffebfffe3c38f0e09f3c55f3bcf3cf3ffffffffffffffeff7fbffef6f336ffdbacb2f8fe762bf8a4955bff03f53ff0fc3f3ff03e3c38f080953c55f3bcf3c53e3c38f0e09f3c55f3bcf3cf3000000000000000000000000
  | 4, 4 => 0x556dbfd400000002baffffffaf9f60ebaaae6b3c30c27776dddbfdb6f8da7f2bf8b004490000510d000009140014955bff03f53ff4fd3fbff435d7dfff1ff5fffafc7f3ff0f081430f036003a00c030c300ffffffffffffffffffffffff
  | 4, 5 => 0xb6aa4ccfd0ac0cfcbd0c32fc6773efcdb9dbed8fa7e3be8b580c92304604922240114104d8cc93324734d33348d54d35d88803324224022240000924d8cc93324734d33348d54d356e224ffd92880a8ae4002b882777fddffffffcccb7bbfbef
  | 4, 6 => 0xe3c20f0e09f1455f3bcc3cf3480092200000911348454410eff7ffffbffbffdffffffffb015520002d53600002b2800327336ccdb8cb2888a622a28adbfc9776fffddaa242b16bafb7ff6ddfffff6ffdbffebfff26224ccd90880cccb50832c8
  | 4, 7 => 0x6c03faa90002b00ae403c000fffffaa92402bfffffffd450fffffaa92402bfffffffd4506c03faa90002b00ae403c0002f377cfdbecb3eccf73af3ca14284001c00c00a00400000cb7fffddffffffffdbfffffffe3c38f0e09f3c55f3bcf3cf3
  | 4, 8 => 0x92a80556dbfd4ff5194c3fff6f77fffdbfdbffcff7fbffcb2777fccdbddbf888a6b3e28bfeaa4fffd2ac0ffffd4c3ffc00000556dbfd400000002baf6f336ff932022fcff76abf401c3c70f1f60c3aa0c430c30c93fc0444bcc90ff51bfc36da
  | 4, 9 => 0x2733688920022dddbf6e94509088000240240070180c0074e3c38f0e09f3c55f3bcf3cf327336ccdb8cb2cccb72ab2caffffffffffffffffffffffff48009776dbfdd00240016baff3ff8f0e2df3cfff3bff3cf38280050600a00555194c3cf0
  | 4, 10 => 0xd8cc92200400922240914000e3c38f0e09f3c55f3bcf3cf3f3ff8f5effffcaaa22b32bafd9ddbff27f77ff3fcbf7ff37a7f36d8f29f36dddbfeebcf3a7f36dcfb9fb6cccb7aabaebfeaa4fffdbfd4ffffd4c3fff00000556d2ac000000002bac
  | 4, 11 => 0xe3c38f0e09f3c55f3bcf3cf3ffbb6ffffaef2fffff6ebffe0000000000000111084404106f77fff93f53ff8fe7f3ff03feaa4fffd2ac0ffffd4c3ffcfeaa4fffd2ac0ffffd4c3ffcd9ddb3326f77f22242b3c927ffffffffffffffffffffffff
  | 4, 12 => 0xb7fe4ccdb4880ffdbffc36d827336ccdb8cb2dddbf6eb6daf3ff8f5effffcfff3bff3ffffeaa4fffd2ac0ffffd4c3ffcefc3ffaf09f3f55fffcffcf3fffffaa92d53ffffffffd4530155b0002402b00002b3c00027336ccdb8cb2888a622a28a
  | 4, 13 => 0xd8cc92200400933348d54410feaa4fffd2ac0ffffd4c3ffc93fc0556fffd4ff51bfc3fff26224ccd90880cccb50832c8d88803324224033348440d3400143000240030000030c000f7ffefdfffffefffbfffbffffffffaa92402bfffffffd450
  | 4, 14 => 0xe3c38f0e09f3c55f3bcf3cf3b6aa400fc0ac00f03c0c00fc2403688900022008a402800026236ccd908a2cccb50ab2c8e3d7bf0e2df3f55f3bfffcf31c3c70f1f60c3ff5dd7cd75c484492200510d002409140016f77ffffffffffcff7fbffef
  | 4, 15 => 0xd9ddbff27f77fb3bcaf7ef3727336ccdb8cb2cccb72ab2cae3c38a080953c55f3bcf14531c3c40f1f60c0aa0c430030c27336ccdb8cb2dddbf6eb6dae3c38f0e09f3c55f3bcf3cf32403688900022008a40280000155b0002d53f00002b3c003
  | 5, 0 => 0xdbfc9776fffddff75bfd7ffffeaa4fffd2ac0ffffd4c3ffc27336ccdb8cb2dddbf6eb6dab7ff688924022eecb7ba904083c0050609f145551bcc3cf327336cddfacf2cccb72ab3cefeaa4fffd2ac0ffffd4c3ffcefc3ffaf09f3f55fffcffcf3
  | 5, 1 => 0x92a80556d2ac0aa000002bac27336ccdb8cb2c8ca722b28afeaadfffd2ac9ffffd4d7ffc000000000000000000000000273368c9b00a2cccb72a924893fdb556fffffff51bffffff9ffc75f7fffd7ff5dffcffff6f77fffdbfdbffcff7fbffcb
  | 5, 2 => 0xb7ff6ddfffff6ffdbffebfff4955bff03f53fe0ec3b3fb03b7ff6ccdbccb2eecb7bab2ca83c1850609f3c5551bcf3cf393fc05062df14ff51bfc3cf3ffff6fffffff6ffffffebffff3eb8f5edbffcfff3bcf3fff93fc0556fffd4ff51bfc3fff
  | 5, 3 => 0x2733688928432cccb72a9042e3c38f0e09f3c55f3bcf3cf326224ccd90880dddbd4c36d8d8cc93324734d33348d54d356f77fffdbfdbffcff7fbffcbfebe7ffff6ac3ffffd7cfffc1c2840f1d20c0aa0c400030cfffffaa92402bfffffffd450
  | 5, 4 => 0x83c0050609f145551bcc3cf326224ccd90880cccb50832c8ffea4fffdbfd4aaae6802baffffffffffffffaaae6b3ebafe2820f0e09f1455f394c3cf34955bff0ff5fff0fc3f3ff0fb7ff6ddff6ae2ffdbffebffc4955bff03f53ff5fdbffff53
  | 5, 5 => 0x93fc0556fffd4ff51bfc3fff0000000000000000000000000000000000000555194c1450fffe4ffffffd4ffffffc3fff27336ccdb8cb2888a622a28afeaa4fffd2ac0ffffd4c3ffce3c38f0e09f3c55f3bcf3cf32733688920022cccb72a9040
  | 5, 6 => 0xffffffffffffffffffffffff2733fccdb8cbbcccb72bf2cab6aa400fc0ac00f03c0c00fc6c03faa90002b00ae403c0000155b0002d53f00002b3c00327336ccdb8cb2cccb72ab2cae3c3bf0e09f3f55f3bcffcf327336dcfb9fb6cccb72abaeb
  | 5, 7 => 0x2733688920022cccb72a9040908800024024003008040034d8cc93324624933348d54d34d9ddbaa02402bf3fcbf7d4102622400d808800c0340800c8ebc3bfae09f3f55ffbcffcf327336c8d28c32cccb72ab0c2b7ff688924022aa8a6b28000
  | 5, 8 => 0xfffffeedbccbbffffffff6dafffffffffffffaaae6b3ebafffffffaf2df3fffffffffcf31c3c70f1f60c3aa0c430c30cfeaa4fffd2ac0ffffd4c3ffcfeabffffd2aebffffd4ffffcfffffaa92402bfffffffd4500155b0002d53f5551bffd453
  | 5, 9 => 0x1c3c70f1f60c3aa0c430c30c93fc0556fffd4ff51bfc3fff4955bff03f53ff0fc3f3ff0326224ddfdbfd4cccb5083bef93fc0556fffd4ff51bfc3fffb7ff6ddfffff6ffdbffebfffdbfdbff03f53ffffdbffff53d9ddbff27f77ff2fc3f3ff27
  | 5, 10 => 0xffffffffffffffffffffffff00143000240030000030c00093f80556fbfd4ff51bec3fffd3fd8f56ffffcfff1bff3fff26326ccdb0882cccb528b2c8b7ff6ccdbccb2aa8a6b2a28afffffaf9f60ebfffffffd75c1c3c70a124003aa0c430c000
  | 5, 11 => 0xe3c20f0e09f1455f3bcc3cf3feaa4fffd2ac0ffffd4c3ffcb7ff6ddfffff6fedb7fabfefc3c18f0609f3c55f1bcf3cf3e3c38f0e09f3c55f3bcf3cf3c3c18f000953c55f1bcf3c534955bff03f53ff5fdbffff5393fc0556fffd4ff51bfc3fff
  | 5, 12 => 0xa7f36dcfb9fb6dddbfeebefb4955bff03f53fa0ac2b3eb0383c0050609f145551bcc3cf3e3c38f0e09f3c55f3bcf3cf360038a080002800a20030000b6aa4ddfd2ac0eecb5083bec2733688920022cccb72a9040d8cc93324734d77759dd5d75
  | 5, 13 => 0xfffffffffffffffffffffffffeaa4fffd2ac0ffffd4c3ffcfeaa4fffd2ac0ffffd4c3ffc4955bff03f53ff0fc3f3ff0383c10d0609f3455d1bce3cf3b7bb6ddffaef2eecb72abbeeb6aa400f00a000f03c0c00f0fffffffff6aebffffffffffc
  | 5, 14 => 0xb6aa400fc0ac00f03c0c00fc1d7df0f1ff5ffaa0c6b3c30f4955bff6ffffff0fc3f3ffafefc3cfaf09f3c55fffcf3cf36f77fff93f53fa8ae6b3eb03ffbb6ffffaef2fffff6ebffe4955bff03f53ff0fc3f3ff03e7f3efcfb9fbeddfbfefbefb
  | 5, 15 => 0x6f77fffd3fd3ffcff7fbffc3ffebcfffdbffcfffffcf3fffe3c20f0e09f1455f3bcc3cf3b7fe488924000ffdbffc145027336ccdb8cb2dcdb76ab6ca93fdb556fffffff51bffffff93fc0556fffd4ff51bfc3ffffeaa4fffd2ac0ffffd4c3ffc
  | 6, 0 => 0xfeaa4fffd2ac0ffffd4c3ffc2777f8892d53fcccb7bbd043feaa4fffd2ac0ffffd4c3ffc908800024024013108440434feaa4fffd2ac0ffffd4c3ffc90880000000000300804001000000006c0ac0000000000acfeaa4fffd2ac0ffffd4c3ffc
  | 6, 1 => 0x2402488900000008a4000000daa80776d2ac0ff7594c3ffcd9ddb2202402b3334af7c410480092200000900240014000b3ff0d5effff4ffd3bfe3fff93e80556dbfd4ff51bcc3fff4955bff03f53ff1fcbf7ff130155b0002d53f00002b3c003
  | 6, 2 => 0x4800022000000002400000000000044498c900000000228a1c3c70f1f60c3aa0c430c30cfffffffffffffaaae6b3ebafffffffffffffffffffffffff4800922000009002400140006f77faa92402bf8fe7f3d4006763cfcd99dbcdcfb7cb3ecb
  | 6, 3 => 0xb7ff6ddfffff6ffdbffebfff27336ccdb8cb2cccb72ab2ca27336ddffaef2cccb72abbee0c0070a100003000c400c00093fc0556fffd4ff51bfc3fff25136cc938432c0ca722b20200000556dbfd400000002baf2777fccdbddbfcccb7bbf2cb
  | 6, 4 => 0xffff6fffffff6ffffffebffffffe4ffffffd4ffffffc3fffffffffa92d53fffffffffc532777fccdbddbfcccb7bbf2cb26224ddfd2ac0cccb5083becb6aa400fc0ac00f03c0c00fcfffffaa92402bfffffffd4502622400d8088008024000088
  | 6, 5 => 0x50609f14555194c3cf3ffffffffffffffffffffffff373f6cddfecf2eecb73ab3ceffffffffffffffffffffffffb7ff6ddfffff6ffdbffebfff6f77fffdbfdbffcff7fbffcbe3c38f0e09f3c55f3bcf3cf3e3c38f0ec9ffc55f3bcf3cff
  | 6, 6 => 0xd8cc93324734d32340d14d2527336dddbbdb6cccb72abbcb0001b0000002b0000003c000fffffffffffffaaae6b3ebaf00000556dbfd400000002bafe7c3ef8f09f3e55fbfcfbcf3b7ff6ddfffff6ffdbffebfff2777fccdbccbbcccb7bbf2ca
  | 6, 7 => 0x1124334400000000925e3c20f0e09f1455f3bcc3cf3ebd7bff83f53ff5ffbffff53fffffaa92402bfffffffd450dbfdbff6ffffffafc3f3ffaf93fc0556fffd4ff51bfc3fffc3c18f0609f3c55f1bcf3cf3243368c9b00a2888a4228208
  | 6, 8 => 0x6f77fffdbfdbffcff7fbffcbb6aa4ccd90880ffdbd4c36d8fffffaa92402bfffffffd45093fc0556fffd4ff51bfc3ffffffffffffffffaaae6b3ebaf011120002843200002228002f3ff8f5effffcfff3bff3ffffffffffffffffaaae6b3ebaf
  | 6, 9 => 0x6773efcdb9dbe88aa6a3aa8b4955bff03f53fa0ac2b3eb036f77fffdbfdbffcff7fbffcb00000556dbfd400000002baffffffaa92402bfffffffd4504800922000009002400140000000000000000555194c145093fc0556fffd4ff51bfc3fff
  | 6, 10 => 0xfebe7ffff6ac3aaae430ebac240240090000000024000000fffffffff6aebffffffffffcb7fb6ddffbff6ffdbfeebfffe3c38f0e09f3c55f3bcf3cf393fc0556fffd4ff51bfc3fffb7bb6ddffaef2ffdbf6ebffe27336ddffbff6888a622abaf
  | 6, 11 => 0x27336ddffbff6cccb72abbef93fc3556fffd7ff51bfcffff6f77fffdbfdbffcff7fbffcbd8889222402490324805403427336ccdb8cb2cccb72ab2ca00000556dbfd400000002baf6773ea892002adcfb7eb944026224009000000c034080040
  | 6, 12 => 0x50609f14000000028a3fffffeedb48abffffffff6d8fffffaa92402bfffffffd45027336ccdb9db6cccb72ab2cb27336cc938432cccb72ab242fffffaa92402bfffffffd450f3ff8f5effffcfff3bff3fff27336ddffbff6888a622abaf
  | 6, 13 => 0xd8cc93324734d33348d54d35fffffffffffffaaae6b3ebaf480093324334d00240014925dbfc0776fffd4ff75bfc3ffff3eb8f5edbffcfff3bcf3fff90cc90024534d0300895403526224ccd98c90cccb50832cae3c38f5edbffc55f3bcf3fff
  | 6, 14 => 0xdbfc9776fffddff75bfd7fff93fc0556fffd4ff51bfc3fff1c3c70f7f6ac3aa0c430c3acfffffffffffffaaae6b3ebaf83c00500095145551bcc3c534955bff03f53ff0fc3f3ff03988c10324624123048144134fffffaa92402bfffffffd450
  | 6, 15 => 0xb7bb6ccdb8cb2ffdbf6eb6da6c03faa90002b00ae403c0002777fccdbddbfdddbffff6db27336ccdb8cb2cccb72ab2caf3fe0f5efffd4fff3bfc3ffffeaa4fffd2ac0ffffd4c3ffc6f336aa920022fcff76a9440feaa4fffd2ac0ffffd4c3ffc
  | 7, 0 => 0xe7e3cfcf99fbcddfbfcf3efbfffffffff6aebffffffffffc4955bff03f53fa0ac2b3eb03fffffffffffffaaae6b3ebafdbfdbff6fffffaaac2b3ebaf014180000953c5551bcf14536f63cffd9bdbcfcff7cb3fcbd8cc93220530d33348d54c31
  | 7, 1 => 0xd888033242240777594c1d7493fc0556fffd4ff51bfc3fffb7ff6ddfffff6ffdbffebfff1c3c70f1f60c3aa0c430c30ce3c38f080953c55f3bcf3c53fffe4ffffffd4ffffffc3fff6c03faa90002b00ae403c000b7bb688920022ffdbf6e9450
  | 7, 2 => 0xdbcc97364ff5d7775bdd7df7ffebcfffdbffcfffffcf3fffe3c38f0e09f3c55f3bcf3cf31c3c70f1f60c3aa0c430c30c93fc0556fffd4ff51bfc3fff6f77fffdbfdbffcff7fbffcbd8880ff252240f3fc9443f340000000000000050180c0050
  | 7, 3 => 0xe3c38f0e09f3c55f3bcf3cf30000000000000555194c14504955bff6ffffff0fc3f3ffaf000005501b51400000002b03fffffffff6aebffffffffffc27336ccdb8cb2cccb72ab2cad8cc93324734d33348d54d354955bff03f53ff0fc3f3ff03
  | 7, 4 => 0x4955bff03f53ff0fc3f3ff03feaa4fffd2ac0fafe5403fac66224fcd90880dcfb5483ec80155b0002d53f00002b3c0036c03caa90002800ae403000027336c8d28c32cccb72ab0c200000050d20c00000000030c93fc0556fffd4ff51bfc3fff
  | 7, 5 => 0x1c3df0f1f60ebaa0c433c30cffbb6ffffaef2aaae622abae6e224aa900000fcff54814400155b556fffff00002b3ebafffffffaf2df3fffffffffcf300000000000000000000000027336ccdb8cb2cdcbf2eb2da000000000000000000000000
  | 7, 6 => 0x555194c14500155b0002d53f00002b3c0036c03faa90002b00ae403c000e3c38f0e09f3c55f3bcf3cf34955bff03f53fa0ac2b3eb0300000050d20c00000000030cdbfdbff6ffffffffdbffffffb7ff6ddfffff6ffdbffebfff
  | 7, 7 => 0x6c17faa92402b00ae433c000183c30f0f60c3aa0c030c30cfffffaa92402bfffffffd450b7ff6ddffeef2ffdbffebffe6f77feedb48abfcff7fbf6c8fffffffffffffaaae6b3ebaf2733688920022cccb72a904093fc0556fffd4fa503f03faf
  | 7, 8 => 0x6f77fffdbfdbffcff7fbffcb26224ddd92880fcdb5483fc893fc0556fffd4ff51bfc3fff27336ccdb8cb2888a622a28afffffaa92402bfffffffd4506c03faa90002b00ae403c0003c3e70f9f60c3aa0e430c30c0155b0002d53f00002b3c003
  | 7, 9 => 0xfffffffffffffaaae6b3ebaf1c3c70f1f60c3aa0c430c30cfffffaa92402bfffffffd4501c3c75f7fffd7aa0c430ebaf6f33feedb8cbbccef72bf2caffebcfaf09f3cfffffcf3cf3e7c3cf0f09f3c55f3fcf3cf36f77fffdbfdbffcff7fbffcb
  | 7, 10 => 0x556dbfd400000002baf6f77faa92402ba8ae6b3c00026224ccd90880cccb50832c8b7ff6d8f2df36ffdbffebcf36e224eed90880fcff54836c82777688924022fcdb7fa94406f77feedbccbbf8fe7f3f68a0000000000000555194c1450
  | 7, 11 => 0x4955baa02d53ff0fc3f3d403ffffffffffffffeff7fbffef6f33feedb8cbbccef72bf2ca27336ccdb8cb2cccb72ab2cafffe4ffffffd4ffffffc3fff2733688920022cccb72a90401c3c70f136003aa0c430c30093fc0556fffd4ff51bfc3fff
  | 7, 12 => 0xa7f76ddfbffb6fddbffebffbfffffaa92402bfffffffd4500000000000000555194c145027377ccdbccb3cccb73af2ca000000000951400000000003d8cc93324734d33348d54d35d8cc03324734433348d40d3500000556dbfd400000002baf
  | 7, 13 => 0xffba4ffffaed0fffff6c3ffe6c03faa90002b00ae403c000d9ddbff03f53ff3fcbf7ff13fffffffffffffaaae6b3ebafd8cc92200400977759dd5450c3c18f0609f3c55f1bcf3cf30155b0002d53f00002b3c003f7ffefdfffffefffbfffbfff
  | 7, 14 => 0xe7f3eecdb8cbaddfbfefb6dae3d78f5e3ff3cf5f3bff3ff3e7f3ea892002addfbfef9450e3f38f4eb9fbcddf3bef3efbfffffffffffffeeef7bbfbefebd7bffe3ff3ff5ffbfffff3fffffeedbccbbaaae6b3e28ae2820a080000055f394c1450
  | 7, 15 => 0xffffffffffffffafe7f3ffafb6aa4009000000f03c0c00506b57bffc3fd3ff4ff3fbffc3ffffcfffffffcfffffff3fffebd7bffe3ff3ff0fe3f3ffa3ffffffefbdfbfffffffffefbe7f3ef8f29f3eddfbfefbcf3fbffbffefffffffffbffffff
  | 8, 0 => 0xfffe4ffff6ac0ffffffc3ffcdbfdbff03f53ffffdbffff53e7b36fcfb8eb2ddfbf6ebefac0c083020130c11308c50c31ffffffffffffffffffffffffffffffffffffffffffffffffffebcfaf09f3cfffffcf3cf3ea820ffe12a00f5ff94c3ff0
  | 8, 1 => 0xfffffeedbccbbffffffff6dae7f3efcfb9fbecceb7abbaebfffffff93f53ffafe7f3ff03e6a24fcf90a80ddfbd4c3ef8ffffffffffffffffffffffffffffffffffffffffffffffffdbfdbff6ffffffffdbffffff92a80006c0ac00f0180c00fc
  | 8, 2 => 0xfffffffffeefbffffffffffeffbb6eedb8cb2fffff6eb6dafffffff93f53ffffffffff53feaa4faf00a00ffffd4c3cf0ffffffffffffffffffffffffffffffffffffffffffffffff92a8000000000ff5194c1450a282000e00a00050380c00f0
  | 8, 3 => 0xe7f3efcfb9fbe88aa6a3aaabebc38ffe1bf3cf5ffbcf3ff3ffffffffffffffffffffffffffbb6aa920022fffff6e9450fffffeedbccbbffffffff6dafffffaa92402bfafe7f3d400ffffffffffffffffffffffffebd7bfae2df3ff5ffbfffcf3
  | 8, 4 => 0xffffffffffffffffffffffffffebcaa900028fffffcf1450fffffead2cc3bffffffff4d2ffffffffffffffffffffffffffffffffffffffafe7f3ffaff3ff8a0824028fff3bff1450e3830f0e08e3055f3b4e3cf2b6aa400fc0ac00f03c0c00fc
  | 8, 5 => 0xffffffffffffffffffffffff90cc01124734433108d40d35e3c38f0e00a2855f3bcf3cf0ffbb6ffffaef2fffff6ebffefffffff93f53ffffffffff53ffbb6ffff2ae2fffff6ebffcfeaa4eed90880ffffd4c36d8ffffffffffffffffffffffff
  | 8, 6 => 0xfffffffffffffeeef7bbfbefffebcfffd2ae8fffffcf3ffcfeaa4aa900000aaae4000000ffffffffffffffffffffffffe3c38f0e09f3c50f23c33ca3fffffff93602bfffffffff5093fc05062df14ff51bfc3cf3ffffffffffffffffffffffff
  | 8, 7 => 0xfffbeffffbffefffffefbfffe3d3afce39f3ed5fbbefbef3fffffffffffffffffffffffffeaa4fffd2ac0eeef5083becdbfdbff6ffffffafc3f3ffaffffffffffffffeeef7bbfbefffab4fffdaef0fffff4e3ffe93fc05503f514ff51bfc3f53
  | 8, 8 => 0x4b75bff4bfdbffcfd3fbffcbe3c38f0e09f3c44e338b38e3fffffeedbccbbeeef7bbf2caffffffffffffffffffffffffffffffffffffffafe7f3ffaffffffff93f53faaae6b3eb03fffe4aa924000ffffffc1450ffffffffffffffffffffffff
  | 8, 9 => 0xfffffaa92402beeef7bbd040ffffffffffffffafe7f3ffafe3c38a080002800a22830000ffffffaf24a2bffffffffcf0ffffffff3ff3fffffffffff3484493300710d30340d14d01ebd7bffe3ff3fa0ae2b3eba3feaa4ff912000ffffd4c3f50
  | 8, 10 => 0x93fd2dd6ffff6ffd9bfebffffffffee93c43bffffffff652e7f3efcfb9fbeddfbfefbefbe3c38e0c08c3855f3bcf34d283d405563ff14f551bfc3ff3fffffffffffffeaee7b3fbaf93fc000024000aa002b00000f3ff8f0e2df3cfff3bff3cf3
  | 8, 11 => 0xe2820f0e00a0000a200028a0ffbb6ffffaef2eeef72abbeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfc0ff6fffd4fffdbfc3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1118 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1118 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1118 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1118 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | 7 => 401
  | 8 => 195
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xa86d112994eefe0134194d792ce98a79
  | 7, 0 => 0x228d49a22272cfa3220049b521aab8b821811b9d21758c33213bcf5820e552502095c482208cecac1f3d62c71ef776ca1e9c7e4d1dd37b561d9eec041d5ce7251ad303bf1a1cd7b01a0e1fe119a37236195e111b1931313f18780cfb1838238b1677a17614cb53df13b00445130cb9c812ba189012344f2212244500122108601002ae950fd0eae90f3ad1d20eb4685e0e21401d0dcbec5d0d69f8b30d16d6460cd142340c51f0e90b9cd77b0b9916730b20270b0adc3d6a0a6775ad099b0d3f0975d7d2091783d608d256430827b3a107c4f17b074f5184060a6a3f0575471604f27c6e04bc783904597f0c0279fc3200fe0bba00ddacaa00ab292d002bd691
  | 7, 1 => 0x4a1cc89e49d14abc4988038847b8accd45805f4b452fd3f8449dc1cb449cab7f43bbe51b421dfd1941c9edef41ac3231414c2a24403b1c193f3ff5ea3e29e5f33d7fd1de3d79f0be3d6446dd3d5a2c6c3d53b7463c5a87423c3132a73b54e5a03abf5c3539b5888339a231d3399a680e393070e1391876fc37235dc337230fee36fff84636e9b4de35ab76f535758123348b8d2f343e2e1c33ad0e69330fd5ca32f7a626327e91ab2ff1a14d2fc206492fab20bf2e51cea52e44bd4a2e06bcc32dc2b55f2db8c1c32d2626e52c6796e52bb7946e2aa9d01f29689b0727531fb926cf67d326256a522592bbe823f4142323bd7fd6239816802362218522e2f89f
  | 7, 2 => 0x72ba791d728c1df77261ed79717cb6c070c409cc705096566dc9ac696da735336d9071996d0f56f16cd6c8606c85ab036c236a166c15e9156bdbbe3f6bc734426ba53ddb6a9dabb869ff3b9a6889e07367bc2ba9679e9220679d2e7c66a5e3ea65cee4de65a07173655ad61764b2fce3640b0b2163e0daa3638280e962ccf2c460fd27c860cf222d5fd8f5d75fc444005f7f5aa35ec9c80b5e5e75555d81b6995d2738d75c19f3645ba40c035b72c7095b2b97465a42c99259cbb91359b50b9858abd5f6588dd5fc5878739b548979ee5459f5dc53f4d42853ba1c82510572814ff74e764fee32ef4ddd2f934dcababa4d6518eb4d51dbb64c76b6584bd466e3
  | 7, 3 => 0xa11191f49f15a4db9ee8402f9ec525f09e937c8b9e57715f9e2165459d693aad9b69b2ca9a8f70539a3a2cdd9a1f04419937aee3985979a397acbdb19757991a97457b0a97033c9d95c5ea9c93b70d16928f374991607a009113b1af9085ce4d8faa386b8eec82708eac1c1c8d6196138b7973b78b4205528b41cc588afb01f28a6c67b389a8159289602e07890870db882df26787b34bc384b352ac83d55b4e83b1fbbd81f6aa92817ed1338146080f800163fe7fefb15a7efe815e7e36f1407e1a41d17d6d98b07d3698b97cea26557bfd909a7bfbc7d07b3c6fc47b35cfc17b2df68d7ae5581c7a71e259787d4dbb78273e6277cebe5e7752afe97378819a
  | 7, 4 => 0xcbc0b069cb503a95cace491fca82e4d1ca1b98ddc9544dabc952a32ec8f6e72fc8f25432c8894cafc8844109c7e3b267c439c78cc3569fdbc25b691bc1816788c16ce0f6c03691f8bfc0ef26be31eb63bdb64b1ebd0f724abbf8801ebbacd4a2ba28122bb99d2edcb98de3f4b89f86c5b8326cf4b7599c14b73af671b6b87180b53d267fb3a760c3b1bad7c1b14d27d4b12b8a76b1209a82b0986419afcd29d1af44bdc4af18598aaf12edf9af03fbbaaedcd46bad081b71ab658904ab0356ffaaab4b85a8b0567ea8a488f4a890d603a6b39975a5d11986a56db6dba51e3323a4f402a5a4bc5e18a48c7509a454e127a431885aa2d6c9e2a20951b7a1aa2898
  | 7, 5 => 0xf76ac41ff6819ca5f5fe56ccf4119e02f2426102f23eb278f1558e16f128040bf0efa983f01e2c64eefdf988eee682d4ebc13645ebbf6fd7eb5b6847ea43a18aea27aeb4e9608915e8d49d57e804970ae6d02b6de5cf861ae5ba54d6e53c10bfe444d4e2e43165f4e3d1af63e2e37376e2e25028e270f368e2134819e0943642dfe55561dfcc4edcdf9f142bdf752a01df6a9961dedfcd84dede42f7debad3e1de6f68a2dc7deda3dc1e7956db89aee9db640746db322c43db2c0f0edb126aabdaeafa2fd9d9559ed7d56081d7c9d0fdd7494f29d70629ebd4faffb6d4f9c91cd4d75b0cd2a1eb78cf1008b0ceb9b6ddcdb430fbcd88a925ccf611f9cbf93ee8
  | 7, 6 => 0xffbe93ccffa51c9eff5e4a71ff27f417fdde9c9bfd9364acfd0dbf9cfcef2995fbb3eaeffb7b65c8fb48ea22fb3647f0f9fde3c6f905cab7f8a2bf48f882ce78f7cb9982
  | 8, 0 => 0x44bce07c43007ac441063c8740fbaa5140c7e7073ff68f7c3ef803273eeef4383e95daab3dd234a33d5b38783cc3a4413b7a38d33ad1ad2e3a93fdb63a5d6d8d375cae6736a4a3bc3674907335758c3a353ad8eb31cd2cc230290db42eaf12402eada9342dbc729b2d4e2c012b44983c298a64c92946da27281f543524ebbc02237eb47f22a83ace227957f721bca9591dedaf2f1b5837d81b23c1681aea0a4d1a017ca4166637bb165c071915d5932113753dcd134c04e31203cd3d0fccaf800f1efb710e0eabe20e0815b50dd52f760d82bce40a318f1509d68ccf07db97c8060e483705dedabf053879fc0449746d03b7b6530373a72900e490f200e34df1
  | 8, 1 => 0xa31aba409f665d639e6b37349db428559be8037b9b53d30199a889eb988a940b96d0746a95cf9faa9422854892e93b1e9222e7708e6174548c564a1f8a5c00318870e3ea87eccaff86ca8c498552cf1785096e75847d64f584515c627df89e587b9511f57b42f7367a73dcc5762e800a75835276757c98e9748f851c73ce2ab671ed8a396ffad12e6fe334a96fdeeb236fc23a426dbc6b376992b6f7687be4eb686b79bd67fd978d6673a3f364fe0ced638c7ff962c0d36d61acaf406123ef4760e2837260b4fdac60800df65d931383586cdc5d56f6dacc563eb45255eec6f453064a725169f3c250a5f51e4999d4f8475dbbe8455186bb4518904744fac764
  | 8, 2 => 0xf7965a78f6288c93f4d53b27f4985f28f4062968f3b5d1abf27bd459f110d2ecf0cb414af08bbb4af023cf4befced22eeda38237ecdca221ea6b2033ea52f08fe2a438f4e04b7191def13f23ddcd5c28d9ce1a0cd8a178c2d85ec19bd7202886d5785759d3360f72d20732cdd12c9509d0a04b2cd037d80ccf539ec1ccf7257bccaea0ebcaea6e3dcad798a1c8d4d1d4c6961c3bc5d12534c3c94e1ec32161ebc319c056c28895cfc2838668bffa6377bf203be4bf043721beaa9bedbc493651b8d96746b8c5c946b873dd03b5f3d32ab2f317fab1c03c6daec60e88ae13f666ad2b887facd12ef0ac905a35ab2c30bbaaa5def9a873edcca787170ba4219285
  | 8, 3 => 0xff1600c5fbb07c3ff83aaf27
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x16c2a122
  | 7, 1 => 0x2e09c02
  | 7, 2 => 0x32120231
  | 7, 3 => 0x4c0622a2
  | 7, 4 => 0x65328a09
  | 7, 5 => 0x6607876a
  | 7, 6 => 0x31e51949
  | 7, 7 => 0x44919800
  | 7, 8 => 0x8b98c9f2
  | 7, 9 => 0x2e26a209
  | 7, 10 => 0x8c866024
  | 7, 11 => 0x4e30675a
  | 7, 12 => 0x218b
  | 8, 0 => 0x7e232f58
  | 8, 1 => 0x55fb0334
  | 8, 2 => 0xaac9064d
  | 8, 3 => 0x6b20c824
  | 8, 4 => 0xc755b16f
  | 8, 5 => 0x909803d8
  | 8, 6 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 840 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2978 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 2976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2978 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split z7_1440 (range_split z7_1456 z7_1472))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split z7_1616 (range_split z7_1632 z7_1648)))) (range_split (range_split (range_split z7_1664 (range_split z7_1680 z7_1696)) (range_split z7_1712 (range_split z7_1728 z7_1744))) (range_split (range_split z7_1760 (range_split z7_1776 z7_1792)) (range_split z7_1808 (range_split z7_1824 z7_1840))))) (range_split (range_split (range_split (range_split z7_1856 (range_split z7_1872 z7_1888)) (range_split z7_1904 (range_split z7_1920 z7_1936))) (range_split (range_split z7_1952 (range_split z7_1968 z7_1984)) (range_split z7_2000 (range_split z7_2016 z7_2032)))) (range_split (range_split (range_split z7_2048 (range_split z7_2064 z7_2080)) (range_split z7_2096 (range_split z7_2112 z7_2128))) (range_split (range_split z7_2144 (range_split z7_2160 z7_2176)) (range_split z7_2192 (range_split z7_2208 z7_2224)))))) (range_split (range_split (range_split (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304))) (range_split (range_split z7_2320 (range_split z7_2336 z7_2352)) (range_split z7_2368 (range_split z7_2384 z7_2400)))) (range_split (range_split (range_split z7_2416 (range_split z7_2432 z7_2448)) (range_split z7_2464 (range_split z7_2480 z7_2496))) (range_split (range_split z7_2512 (range_split z7_2528 z7_2544)) (range_split z7_2560 (range_split z7_2576 z7_2592))))) (range_split (range_split (range_split (range_split z7_2608 (range_split z7_2624 z7_2640)) (range_split z7_2656 (range_split z7_2672 z7_2688))) (range_split (range_split z7_2704 (range_split z7_2720 z7_2736)) (range_split z7_2752 (range_split z7_2768 z7_2784)))) (range_split (range_split (range_split z7_2800 (range_split z7_2816 z7_2832)) (range_split z7_2848 (range_split z7_2864 z7_2880))) (range_split (range_split z7_2896 (range_split z7_2912 z7_2928)) (range_split z7_2944 (range_split z7_2960 z7_2976))))))))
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
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1437 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 1424 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1437 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704)))))) (range_split (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784))) (range_split (range_split z8_800 (range_split z8_816 z8_832)) (range_split z8_848 (range_split z8_864 z8_880)))) (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960))) (range_split (range_split z8_976 (range_split z8_992 z8_1008)) (range_split z8_1024 (range_split z8_1040 z8_1056))))) (range_split (range_split (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136))) (range_split (range_split z8_1152 (range_split z8_1168 z8_1184)) (range_split z8_1200 (range_split z8_1216 z8_1232)))) (range_split (range_split (range_split z8_1248 (range_split z8_1264 z8_1280)) (range_split z8_1296 (range_split z8_1312 z8_1328))) (range_split (range_split z8_1344 (range_split z8_1360 z8_1376)) (range_split z8_1392 (range_split z8_1408 z8_1424)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 64 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340256100011770718535453646925087113216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102042__k11_aux

theorem PEqualNP.Outside.V_meta_102042__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256100011770718535453646925087113216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256100011770718535453646925087113216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102042__k11_aux.upper, PEqualNP.Outside.V_meta_102042__k11_aux.lower⟩
