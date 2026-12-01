import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102372__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccc00000000cccc000000000000ffffcccc00000000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfc00000000cccc000000000000fffffcfc00000000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0f0000000f0000000f0000000fffff0f0f0000000f0000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeccaa00aa00cccc000000000000ffffeeccaa00aa00cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaf0fa00aa00f0000000f0000000fffffaf0fa00aa00f0000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcfcf0000000fccc0000f0000000fffffcfcf0000000fccc0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffefcfa00aa00fccc0000f0000000fffffefcfa00aa00fccc0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(18, 50), (34, 50), (34, 98), (48, 50), (48, 112), (66, 98), (80, 112), (82, 114), (96, 98), (96, 112)]
def r1sG : List Nat := [18, 34, 34, 48, 48, 66, 80, 82, 96, 96]
def r2sG : List Nat := [50, 50, 98, 50, 112, 98, 112, 114, 98, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [52924204999218]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc78d929fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffedb6bff4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 96, 100)] (by decide +kernel) (by decide +kernel) low_114

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (24, 28), (36, 100), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (68, 100), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (96, 112), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 20, 24, 36, 44, 44, 48, 52, 52, 56, 56, 68, 76, 76, 80, 84, 84, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [28, 28, 28, 100, 60, 108, 112, 60, 116, 60, 120, 100, 92, 108, 112, 92, 116, 92, 120, 100, 112, 108, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [114539134721124, 114573292346480, 61763381912604]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x69e458d8
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001111111111111111000000000000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c03fc7ff8000f8f8d98d8d40dcddf80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3eb7fc7ffd68afafaf9adadd5dddffd6d68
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 73), (11, 75), (18, 50), (19, 51), (25, 89), (26, 58), (27, 59), (27, 91), (34, 50), (34, 98), (35, 51), (35, 99), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 50), (48, 112), (49, 51), (49, 113), (56, 58), (56, 120), (57, 59), (57, 121), (65, 73), (66, 98), (67, 75), (67, 99), (72, 73), (74, 75), (74, 106), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 98), (96, 112), (97, 99), (97, 105), (97, 113), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [9, 11, 18, 19, 25, 26, 27, 27, 34, 34, 35, 35, 41, 42, 42, 43, 43, 48, 48, 49, 49, 56, 56, 57, 57, 65, 66, 67, 67, 72, 74, 74, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 96, 97, 97, 97, 104, 104, 104]
def r2sG : List Nat := [73, 75, 50, 51, 89, 58, 59, 91, 50, 98, 51, 99, 105, 58, 106, 59, 107, 50, 112, 51, 113, 58, 120, 59, 121, 73, 98, 75, 99, 73, 75, 106, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 98, 112, 99, 105, 113, 105, 106, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [54028028371506, 91504736023152, 106838272586338, 106898167247472, 91444606480994, 61754674602802]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x89efb804
  | 5, 0 => 0xf765664976e9a08269a223af44e7ebd9406dc7aa
  | 6, 0 => 0xd717d1f48122bd3d569c0c2d249a578420203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f00003030303030303030303030303030303f0f0000000000000f0f000000000000c0c0c0c000000000c0c0c0c00000000a000a000a000a000a000a000a000a00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000f0f0f0f000000000f0f0f0ff000f000f000f000f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xb65a155a1905382705652105651405
  | 6, 0, 0 => 0xb658a76065a10558a790665827066587406
  | 7, 0, 0 => 0x658a706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0d86e66736ffc0001ffff0000ffc07f803f3fcc723fe10110000007f8000000000001ef00000000606434ffffffe000000
  | 0, 1 => 0x7fffffc0338dc01efee00ffff80003ff83c0e1e1f0f3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c5d9ee66736ffead95ffff6c92ffc07fa97f2e8c72354101192ab407fa95b1162894abef6c28549ae06434fffffff555a93
  | 0, 1 => 0x2aa95b11738dcabefee00549a800024fa3d2ebe1f0f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 5 => 2
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf42dd0a7598e659c
  | 6, 0 => 0x60d528e84f0f0f5c41e4e9c03ec86bce
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 73), (12, 28), (13, 29), (13, 77), (20, 28), (21, 29), (24, 28), (25, 29), (25, 89), (36, 100), (37, 101), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 73), (68, 100), (69, 77), (69, 101), (72, 73), (76, 77), (76, 92), (76, 108), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (96, 100), (96, 112), (97, 101), (97, 105), (97, 113), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [9, 12, 13, 13, 20, 21, 24, 25, 25, 36, 37, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 68, 69, 69, 72, 76, 76, 76, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88, 96, 96, 97, 97, 97, 104, 104, 104]
def r2sG : List Nat := [73, 28, 29, 77, 28, 29, 28, 29, 89, 100, 101, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 73, 100, 77, 101, 73, 77, 92, 108, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120, 100, 112, 101, 105, 113, 105, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [27545260024860, 93652657642569, 61797623482652, 106881020927088, 106846862515300]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0abc55a29ab927ca78b63455073bf584e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00330033003300330033003300330033cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0222222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333333333330000000000000000
  | 0, 1 => 0x333333330000000033333333cccccccc0000000000000000000000000000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4372a064372096854372654726065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e3b83cf63e1f1fc3c3f0630ff00003fffe0000ffc03ff01f0e0e03c3c0f9cf1c1983732cdadffe1c47c309c1ffffffc000000
  | 0, 1 => 0xffffc0001ffff000000000000000003ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x455e3b97cf6fe17154282b0600ff9562bfffe0092ffd03ff51f6e8eabd7d4f9ff3c398f732cdadbaa1c46830901ffffffeabaf09
  | 0, 1 => 0x6a9d40001ffff9562aabae0000000015450f6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x32d3a215
  | 6, 0 => 0xc3e03a50b31c75fe5c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (18, 50), (20, 28), (22, 30), (22, 54), (24, 28), (26, 30), (26, 58), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (66, 98), (68, 100), (70, 102), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 100), (96, 112), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 22, 24, 26, 26, 34, 34, 36, 38, 38, 42, 42, 44, 44, 46, 46, 48, 48, 52, 52, 52, 56, 56, 56, 66, 68, 70, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [28, 30, 50, 28, 30, 54, 28, 30, 58, 50, 98, 100, 54, 102, 58, 106, 60, 108, 62, 110, 50, 112, 54, 60, 116, 58, 60, 120, 98, 100, 102, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 100, 112, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [114573325775472, 99292806145052, 114547656766050, 42152124750898, 114685733117028, 57373925335602, 114573494459492, 114719891528816, 99155367717916, 46567350606898]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 12
  | 6 => 71
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x61e692cb
  | 4, 0 => 0xabb60b1f5071e465
  | 5, 0 => 0xcdce2d228a554ff58440b54971fcbe4471a93f3b6cdb7eae53d2c76e4e7acea647ee271444d93fbb4418263922ad5871
  | 6, 0 => 0xeed5a2e6eb478e99e9698713e8f40b96d7e49649d5a02b4fd53f521ed13923f7cfe75956c7524398c097206db9965a73b6213bcdb43e61abadb1ba19abe7c392a91deb29a5fb77a3a4a4584aa419e321a0aa4f92990ca5d296deb8b09414e0478870eb7687a19852857f3ce282499f8a8091dd527bbcf7f877c76deb752a2be96db104c463a15aab5e9aa0925e1edf145de93095589137cd567c29555204903b4f3ab7d24900c2cb37eff260365b989033f7b7e93391c0272f2285752cc3c1982a39445f29ca8cad24ddc689233de51b20b6c2f51a197a9315f839c614c181cb1498809612432b220e34da390a5ed95e0794ed700466d66f019cfe060114de3f
  | 6, 1 => 0xfdfd1678faa842a3f76ec4ddf28be28ef0d1944fef9b86e2ef1d8f74
  | 7, 0 => 0xfb022fcef5aa3706ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb74fd958263fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af2333f7b7e9183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b41414141400140014001400140014002222222200000000222222220000000054445444500050005444544450005000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155540001555400015554000155540002a2a2a2a280028002a222a222800280055555555000000000000000000000000
  | 0, 1 => 0xaa000000aa000000aa000000aa0000011111111111111111111111111111111002a802a802a802a802a802a802a802ad00050005000500050005000500050000000aaaa0000aaaa0000aaaa0000aaab11111111111111111111111000000002aaaaaaaaa802a802a802a802a802a8055005500550055005500550055005500
  | 0, 2 => 0x2222222222222222222222222222222200000001555555540000000155555556aaaaaaaaaaaaaaaaaaaaaaa8000000050005050500050505000505050005050aaaaaaaaaaaaaaaa00000000000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaaaaaaaaaad5550000000000005555000000000000
  | 0, 3 => 0x88888888aaaaaaaa88888888aaaaaaab55555554000000015554000000000002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000aaaaaaaa88888888000000000000000154015555540155555401555554015556aaaaaaaaaaaaaaa800000002aaaaaaa80000000000000005555555555555555
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0001555400015400000155540001540000008888888800000000888888880000000555555550000000044444444000000000000000000000000aaaaaaaa0000000155555555555400000000000000000002aaaaaaaa8282828000000000000000055550000505000005555000050500000
  | 0, 5 => 0xaaaaaaaa88888888aaaaaaaa8888888955115511551155115511551155115512aaaaaaaaaaaaaaaa82828282828282855555555550055000000000000000000aaaa8888aaaa8888888888888888888955554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a00550000005500000055000000550000
  | 0, 6 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555555555555500550055005500aaaaaaaaaa00aa00aaaaaaaaaa00aa0155555555414141415555555541414142aaaa2222aaaa2222aaaa2222aaaa22255555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8614040840c04
  | 5, 0, 0 => 0x8f0c5015250e2d354821034d52086380544220315503c3380508314d01420cc140520314b014220328050890c501422051c05
  | 6, 0, 0 => 0x880df593661208330e609e203393661220338b649d20339c64820ce340648220339b64820cc3806482683393648220339964880ce2c0648224338066120880d760880c559364823c315365422033806
  | 6, 0, 1 => 0x220314054822033a164a02033936090203380608338d593608330e59364822051d3620338b593648f0ce2d366120880ce64520880ce60880d7593648220338064823c35d3661208338d60883875936
  | 6, 0, 2 => 0x61208f0ce64a6203393648220395364883872d364903c339360880ce91360880ce58064823c338064822171d364820c535364a30880ce64820cc15364822033a264880c52d360880ce59360880ce6566
  | 6, 0, 3 => 0x49a0ce2d3648224339360880c54c0648220e1c0608f0ce59366120880c5648338d2d364820cea13648330e2d364822037d3648220314064820d735369d020339364820cc5d364880d72d366022033966
  | 6, 0, 4 => 0x61208838764822033ac6482203ad364822035c064aa08c3936482a4c39364880ce2d36
  | 7, 0, 0 => 0x4824080ce4dd2c4220339370022033964d804823c3393649d0880ce4dd2c0220339370184822033992a8220339374822290ce4dd20880ce2d37bd20880ce4dd548220339370120880ce01920ae203393748222d0ce4dc04822033936
  | 7, 0, 1 => 0x4820ce353601208330e4d804880ce2d369d20880ce4dc04822035d36482203d4e4dd20880ce59370120883874d98482203393748220339301c04822031536482d080ce4dd20880ce4dc7cd20880ce4df24822033937
  | 8, 0, 0 => 0x4822033936
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc309e30c7c40000f000f000300000000cf6000000f000ff603003cf61cf383b03ff00ff001fc0000f000ff603fc00000000000
  | 0, 1 => 0x3c000e0001c00332cd00cf7b61c3f071f03e3c0000f000f0003fc00ff00ffe030332cd00cf600ffc0f8e0fc1c3e3c0f8e0fc1c3
  | 0, 2 => 0xfccd32ff3084903ffff00001ffffffffffffe000000f600f3803ffffff0000000fc0000ffffe0003fffffffffff000000ff00000
  | 0, 3 => 0x3ffff00cf7fffc0000ff00000ffffffff001fc03ff000000000ff32cd0000000ffc0ffe0fffc3ffffff00001ff000000fffffff
  | 0, 4 => 0xffff00ffffffc03c000ff001c0fc0000ff30800fc000000cf600000000ffffe00ffff000000000fc3cf60000000003c00ff00038
  | 0, 5 => 0xff32cdfffffb6e3f2fde0ff7f7ffffff1cf383bffc0f8000000003ffcd00cf7b603fff6fff39ff033eff1cfffbf003f001f0003c
  | 0, 6 => 0xffffff00cf7b6ffffffe0fc1c3ffc0f8fffffc3fc3cf6ffffe3b03ffcdffcf7fee3fff8fffc1ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb68309a30c704497cf658f28db26228d25cf7246776fd6dff7ff497cf65cf38fb93ff50ff553ff6f7eff7dffffffeabaf92aac00
  | 0, 1 => 0x83d450e8541db2732cd25cf7b61c2b071703e244154f048f00db6c00af00aac002732cd25cf724fffffffafeddbe3d4f8e8fc1db
  | 0, 2 => 0xd8cd32da3084901545000000dbfffffffffff244954f648f28dbffffff92aac00feabaffffff240154506d553ff92ab00ff55324
  | 0, 3 => 0x2776dd25cf7fffeabaffffff24fffffffffffff93ff509200000ffbbef92aac00efd4ffe8feddbffffff92aacdb0000006d553ff
  | 0, 4 => 0xfffffffffffff93ff50ff553ffd88922da30800feabafb7eff240000006d55324ffffff92aac00ffffff92aac0093ff50ff553ff
  | 0, 5 => 0xffbbeffffffb6e7f6fdedff7ffffffffdefbcfbffffff92aac00b7ffddb7cf7b6dbfff6fff7bff6f7eff7dfffff102b001701224
  | 0, 6 => 0xffffffb7effb6fffffffafeddbffffffffffffffffffffffffffb7ffddffdf7fff3fff8fffd3ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 49
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc3d8e7ecb0182da5aae6d0ad6db104c452e5737f4fb186a12ad25ebc1f8e1365
  | 6, 0 => 0xfb022fcefaeccc51fa80ba8ff7a7b8d0f5aa3706f14685fae399ed5fe0379701df64ab5bde441b76d37497c9cf097fc5cbfa0de6c9dcc0d1b07a5041affe837bae5a0ed7ac59e2bfaaa68ab3a17fd5a89e3982378d5c9d2286a2d2a28329b9df78a8109f7829dace74fd958274da41bc721a0e6b672c3e1666e4770a64849e4760b214fe5ea12fa059c88df7556cd20e535ce44951f8bd7947d0e34d449e8a5c35903ac229f9e92f29bc494728dd5a3c28952cea1c041e2e195438b617bcb80914e06d24
  | 7, 0 => 0xffa47019ce630649be7047f6a95904f9a6db65158a8e20287d931250743552236b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000000001d0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1040
  | 6, 0 => 0xd9767b9faafd699e
  | 6, 1 => 0x33bd9e677
  | 7, 0 => 0x5bd5eabe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
def pairsG : List (Nat × Nat) := [(9, 73), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (15, 31), (15, 79), (18, 50), (19, 51), (20, 28), (21, 29), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (25, 29), (25, 89), (26, 30), (26, 58), (27, 31), (27, 59), (27, 91), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 73), (66, 98), (67, 75), (67, 99), (68, 100), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (72, 73), (74, 75), (74, 106), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 98), (96, 100), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [9, 11, 12, 13, 13, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 65, 66, 67, 67, 68, 69, 69, 70, 71, 71, 72, 74, 74, 76, 76, 76, 78, 78, 78, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 90, 90, 90, 96, 96, 96, 97, 97, 97, 97, 104, 104, 104, 104]
def r2sG : List Nat := [73, 75, 28, 29, 77, 30, 31, 79, 50, 51, 28, 29, 30, 54, 31, 55, 28, 29, 89, 30, 58, 31, 59, 91, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 73, 98, 75, 99, 100, 77, 101, 102, 79, 103, 73, 75, 106, 77, 92, 108, 79, 94, 110, 112, 89, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 89, 92, 120, 91, 94, 122, 98, 100, 112, 99, 101, 105, 113, 105, 106, 108, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [58443254751794, 114685733117036, 95860270832713, 86137203869980, 94756883536946, 62901430012188, 29890430135324, 106855452455523, 106881054487152, 99327047984412, 58648236208740, 114551968510570, 95859832861282, 62867071067164, 85879623279644, 58469024549148, 57373807960882, 106855452449893, 95860690263090, 29889992465458]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 18
  | 7 => 365
  | 8 => 366
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf5d78a13e704dad0e0a272b6df4548b4b96108cfb0bbdb88a14648fd9d0b7e098cdb9e19890e09fe730d3cae7009635a594311d44af7acbc3701c3713344f82a17f6bf5a00edbce5
  | 7, 0 => 0x30c187482f3605002efc0c8a2ea2529b2dd1e7c02cc663a72b895bc02adb17f52a6230c029e34875295b6156293cc1c128e734462757fe68274327e326041914259602d1251ff9a024a7126b246cacb824115f1d23daaaca22cbbd57227eed502271615e2175bda520ae5540200418631f5c86281ed15e401ec9a6f71c8e841f1c71e4881baa94c31aefe26619edad7f179f56e016ac241d165248d915c96317150d896313cca60e121012240fec53740f6354fd0e9ae28d0e150fb00ccacdd60c52c6710b9faaee0b37ca880a35e04f098f4acd090bc3260891d3ec07f0224907689f9506e6a5af052a474c04d04f7501e3fbdb01db182601d9bbc6008cadbf
  | 7, 1 => 0x5b0e71645a518d535a047366593190ac57efe95c56b3e7e05566d9d95506e36753b74a9a536a91e25283bea751f3d5ae51bceae64fd24aa64edfaee24e6507c84e04f6154daf738d4c4da15a4bdef1464bdc2bbb4bd606374a43093d49dd75b7498c6bec496638ed494dc8ea491384b7485b9b8f48471d16483e998a4776b23b4634331745553f88434e2aa4428bfec1424d1e51422a4e4241e127b141af5a81406732c93ec2225c3e4b1ee13df1af803dbcd7213dab0aa53d6d90453c2e3a943c26095c3af7f12a3a12801f39c3ebeb39732b50395d73d2390150a33844886a36b585e2365c1b03352a8716347ab70e3352c39633153461328181fc327dfa05
  | 7, 2 => 0x88d88a2d881bae09880cee8687ef607b875bae1686e9adc28645f25584b54a5f848f9194847892e484219e8283af9dc383ad5b2582649a20821844638168d1ec80b062337ebd748f7dd0fff87d475ee27d1437bf7c0960437b7057057b5f54757b205a2c799459167907e91678bfda4377919002776d562d7759196a76f2570572562a0c721be5d9713c407e70d40c7e708c04e0705ddad5703d20ac6ed9ebf36e93a4626dd475796cf2899a6b7f01cc6acac4746a5d6d8d6884795d6782860066e94840669225b265f834e663d7187c63a10d95630a18df62fa3f2960927ba860171ebd5fbf91bb5de5ef405c6f06355c5f392f5bf9ce315bb5aa935b21f82e
  | 7, 3 => 0xba2c554eb94cd0e8b892b45db7d46b43b754e947b5a3bbd3b574d8fab55bb435b5582c3eb54488cab4098ec8b3dc40a1b134eff2aff6235bafe89d7eafa095e0ade8777fad5428b2ad3007c6ac9d4b7eac65e7a8ac5bd2c7ac523555ac16f3faaaf7b587aa5056b2aa1d5a1ca9c70475a92d13a9a71f4004a5ecd2b1a2c9a55ca1bba7cca0c97d869f73db939e5a14da9d1299bd9d0baa739cbc98229c8253ef9b0e5f319b0d9c679a8db0ae9a552cae99a96ef699a7df6a9886f9ef96ec295d96c38503960ed42693b4f31692cbdb9a9248a434913362cd910866ae8f89be728de4625f8dc931fe8d32f1478d1a424e8c4661908c3351a28b00c48f89f3052f
  | 7, 4 => 0xe2f11c14e1db59c8e1d7d1d1e13de105e02fe6a6dfdd4bbcde50faa1dd455094dc40dd8fdc203b73dc198727dbbbd8b2dae8fa02d9ec8cf9d9caaaf8d969bdaed896998dd7b888aed69cffafd63069a2d4c61c2dd4550fcad43ee6d4d40d082cd39c51fed275bea4d240b5b8d202a09cd1d9204fd0f9b3c2d0563805d045cd86cfcce651cf007eb0cefcf6b9ce860bb7cd886acdcc9c318dcc669e25cc478247cc057ca9cb214f4fcb03894cc945605bc813aa97c5bbbe75c56630fac5321e52c53154c8c47e3942c3376a2fc3246cf4c313fc70c17e92afc047c27ebf7ad17dbe14056cbd8f8998bbc864ccbbc3745abb70eca8bb0557aabace1b3bbaa00935
  | 7, 5 => 0xff0e5f39fe8e9fb3fd9c6aa0fc792c06fc6a6169fc5978d2fa6d2ca9f9573119f926833ff8e643b8f8d54773f8b68fc1f85763bff7a652a3f7a0f4e2f4f61812f4c4b163f48dc47df2536c16f2366f09f1e5d68df0b3f493efd50b66edc280a3edb1d2a7ed853575ed784389ecc76811ec1a5c24eb50b2f4eb1ba777ea5ac554ea2a57a9e9d2a346e8975068e7f9ecdfe74bdd42e668c321e5d3c32de5abbc3ae592816be485ba91e3d48edae36cade1e329c42f
  | 8, 0 => 0x326090e231b11721316461b030f8a7682f407caf2ecb0af82e8161812de250752d8fa4172c54b4db2c07c3d52b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a26bb18582603f20d25050bbd24bbdf5924582c84211ed87820d53b2f20d44a152073dbac1d6cc1251cf51ab41a69146e19cec221191da05119056fde179e9253168f19c115c9f8f414e4c63813e03d4013d5d67113525e1412afea6012034bf41134d98b10cf47f7100673930f6354fd0c7be21b0c5d09e50c3965cf0b0609310a7c280e0a1fa6d609362f25090539cd07778738072f7f9a0455b239039fa6b50383e8be02c61e3b0207384501203cb5
  | 8, 1 => 0x5e46c38d5e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c5f392f5c09abb45b104e755b0107145a659f515a3189ca58afec9556cab36256bc14ea555817c954faa4b6536d36bc52f4ce4052c743405259d3f651e8ca4851b693ab5184b1504fd860234ef8d9b44bc1e32f4b7de2204974c04748c49ed048812873485d335648262bfc479eb2bf4747e7a84729fcca454ab35b451c491b44a1f912431145a44210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743fb6052e3f3c68383f2f8ff33ea9d6383e8e344a3e70b6583b6409d33ab90383394fb8b438b59803379bce5137933a553758d8c134fd8f943415ef4933af252d3380ffa7
  | 8, 2 => 0x8379858d8335bccb82912c5381825f16817a4a4980761e00805cdfa17f4e6f717e439ce07e29b6107dbe67387caee35a7cacc4a47c9d6db97c6652a27bf5a68f7be224367b71e4607b6994847b4f81ea7a915ed17a4a86af78bbf1df78684b4e781bbe887761408c7656ba3b75ae762f741e585273d65445739aba4d737e3fee712eded37124643071219ea5709007b36e9f6f316deb298d6ddf9bf86ddf391b6d7021b16ccba2d86c7230226ba28d866b6945db6aad1ab569a020e96990f25068cac95766a00faf669636966633c4bb65a3f96a6256236e623d59bb61c4ca0961aab76f619d587e61437d3a60de9ed75ffebdc45fe8db155ed814615e76f40d
  | 8, 3 => 0xa9167427a7451c10a6ca2c42a69ea38aa6132c8fa53e5d47a3bc95ada2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9d74f3089d5b548d9d4346a79c702a6a9b2729919a1ae87b99f3538199563c299953801d9856c76d973ed5bb971b78fa96bfd52d961097e3943c37c093ef512a93b4f316936e5d7d924c0e4492251e76913ca0a890f3b9b0903fd50c9016997d8fd5b8278f76f72b8ebfc4d98ebcff4e8e446f9c8e2a5d028d7050208cf9d90f8cf5db518ca08ee28bf9ac1f8bf8ef468b313f378af699a08a59084f8a4c21108a31c07588895147887fc317873abcfc873a781286b12f5d869920c38679d8ee863e8dca84554d61
  | 8, 4 => 0xd92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d4950c5cd4289873d303e22ad2e7ae7fd220727dd2093797d170931fd134612bcf7e006acee80324cee4c0d7cdfdc547cb9ed109caa8a944ca6f605dca247a61c9c2ec3ac93813c2c8056c20c74fc98cc749d4ecc57e8c6bc4c3a943c397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c0b1d38bc01f313fbe9151c1bceb6dddbca76cc7bc61b383ba7e2584b9797ea2b8a6039ab7f3667ab6e81122b574d8fab3a73663b36f1e86b3294770b2f97e81b2eae545b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13ae0204a9acf5c393ac857047aba938e9aba72f48aaab0016aa8f5eba
  | 8, 5 => 0xfea82cddfe1aa226fcfd74c7fbd7cab9fbb7c077faea3f8cfa3b72c5f8213c27f81e769cf7705476f5d284e5f4e5aef1f2d80fa1f1551f9cef463ff4ee936416ee43f5cfeb9a0147eb6e52dfea5ac554e9b0e5b2e8975068e7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e548998ee5439b84e4ee52bee3e7eb29e3db6be9dffc3c88dff6d8e6dfdbee33df7e4a35df632782df333469df3041e7deea97d0ded08536de1a2cf5dd2676c2db9cc1d4da67937ed980a4da
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eaa83b7fa904481bd85e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f00000f0f0f0f0f0f00000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffff0000ffff0000ffffccccffff0000cccccccc00000000ffff0000ffff00000000ffff0000ffffffffffff00000000ffffffff00000000ffff0000f0f00000ffff0000f0f00000ff00aa00fa00aa00ff00aa00fa00aa00ffff0000ffff0000ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 2 => 0xcccccccccccc0000cccccccccccc0000ffff00000000ffffffff00000000ffffffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000fffffcfc00000000cccccccc000000000000ffffffff00000000ffffffff000000000000ffffffffffffffff00000000
  | 0, 3 => 0xff0000ffff0000ffff0000ffff0000ffffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ffffffff0000000000000000ffffffffff00ff00ff00ff0000ff00ff00ff00fffcfcfcfc00000000fcfcfcfc00000000fcfcfcfcf0f0f0f0fcccfcccf000f000
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ffffffffff00ff00ffccffcc00000000ffccffcc00000000ff00ff00ff00ff00f000f000f000f000cccccccccccccccccccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffff0000ffff0000ffffffff0000ffff0000
  | 0, 5 => 0x33333333333300003333333333330000ccccccccffffffffccccccccffffffffffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffff00ff00ff00ff000000000000000000fffffafaaaaaaaaafffffafaaaaaaaaaffffffff00000000ffffffff0000ffffffffffff00000000cccccccc00000000
  | 0, 6 => 0xffffccccffffcccccccccccccccccccc0000000000000000ffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaafafaaaaaffffaaaafafaaaaaffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff33333333333333333333333333333333
  | 0, 7 => 0xffffffffffffffffffffffff00000000aaffaaffaaffaaffaaaaaaaaaaaaaaaacccccccccc00cc00cccccccccc00cc00ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f000f00000000000fffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f00000f0f00000ffffccccffffccccffffccccffffcccc
  | 0, 8 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccffffaaaaaaaaaaaa0000000000000000ffffffff000000000000000000000000ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00ff
  | 0, 9 => 0xff00ff00ff00fff0f0f0f0f000f000f0f0f0f0f000f000aaffaaffaaffaaffaaffaaffaaffaaff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffffffffffccccccccccccccccffffccccffffcccc00000000000000000000ffff0000ff000000ffff0000ff00cccccccccccccccccccc0000cccc0000
  | 0, 10 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ccccccccccccccccccccffffccccffffcccccccc00000000cccc000000000000ffffcccc00000000cccccccc00000000aaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 0, 11 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0ffffff0f000000000fffff0f00000000000000000ffffffff00000000ffff00000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000
  | 0, 12 => 0xffffffff00000000ffffffffffffffffffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffffffffff0000ffffffffffff0000aaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000
  | 0, 13 => 0xaa00aa00aa00aa00ff00ff00ff00ff0033333333000000003333333300000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacccccccc0000cccccccccccc0000ccccccccccccc0c0c0c0ccccccccc0c0c0c00000000000ff00ffffffffffffffffff00000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000
  | 0, 14 => 0xffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffff00000000ffccffcc00000000
  | 0, 15 => 0x3333000033333333333333333333f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0000000000ff00ff33333333333333333333000033330000aaaaaaffaaaaaaffaaaaaaffaaaaaafffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 0 => 0xf0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000cccc0000cccc0000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffff0000ffff0000ffff0000f0fff0f0f0fff0f0f0fff0f0f0fff0f0fffffcfcfffffcfcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 1, 1 => 0xfefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f00000000033333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000cccccccc00000000ccccccccccccccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000fcfc0000ffff0000fcfc0000
  | 1, 2 => 0xff00ff00ff00ff00ff00ffffff00fffffffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffff0f0f0f0fffffffff0f0f0f0000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffffffffeeeeaaaaaaaaffffeeeeaaaaaaaacccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 3 => 0xfcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffff00000000ff00ff0000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccc
  | 1, 4 => 0xffff0000ffcc0000ffff0000ffcc0000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000ff00ff00ff00ff00ff0fff0fff0fff0fffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffff000000ffffffffff000000f000f0f0f000f0f0f000f0f0f000f0f0ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 1, 6 => 0xffffffff00000000ffffffff333333330000000000000000ffffffffff00ff000000ffff0f0fffff0000ffff0f0fffff0000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 1, 7 => 0xffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff0033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 1, 8 => 0xfffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff000000000000333300003333000033330000333300ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000ccccccccffccffccccccccccffccffcc
  | 1, 9 => 0xf0f0fffff0f0fffff0f0fffff0f0ffffffffffffccccccccffffffffccccccccffffffffffff00000000000000000000ffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffccffccffccffccffccffccffccffcc
  | 1, 10 => 0xf0f0f0f0f0f0f0fffccccccffccccccffccccccffcccccc00000000333333330000000033333333ffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0ffffffffffffffffffffffffcccccccccccccccccccccccc
  | 1, 11 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f
  | 1, 12 => 0x303030303030303030303030303030300000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ffffffffffffffffff000000ff000000ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 1, 13 => 0xffff0000ffff0000ffff00000000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 14 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000
  | 1, 15 => 0xfffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0
  | 2, 0 => 0xfffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xf0740e06008718120403818021b6060240e0600869816040c818020060602408180080180a040185c020060b0100e060080182a140381802136048100e1200801808070300422006080240807030058180f0201c1c016060100e06008358180b0501c0c006048200e060080180a040180802006
  | 6, 0, 1 => 0x60800807030058181f0381802006
  | 7, 0, 0 => 0x30123303818022b70002408071900442007000301204038c4020070003008011809c58007000301204038045e007000240e2e0088842007000305a0703004582b70003054090201c0c00700098121d0380802007000a412040381802007000240e061400444007000303c04030044e0070009812250381802007000240e2403004420070003012071180444007000240e020088842007
  | 7, 0, 1 => 0xe87e090201c0c017000301207030f844007000d81204038185001700098121d038f402007000d818090201c460170002408071e00802007000d81204038080221700030083b0300458007000e8120403808020070003008390300458007000e01204038a00200700030120403808021c7000301204038dc02007000d81835048100e067000300c01138885800700030680b0201c0c007
  | 7, 0, 2 => 0x3012041c920020070011c6c0c048100c2770003012040b8044e0070011818090201c0c007000240807030048a007000d81804030044e2c70003012040381800447000240e020088800437000301204038f4021c7000306a090201c04007000fc12040388c0243700108120403818020070003012040180460007000d81204038b80221700030080703004820070003080040381802007
  | 7, 0, 3 => 0x301207030049e2b7000301e04038046013700030120427018021c7000100e01180b0420070003012040393460007000240c01138884200700030120403004980070011c6c0c0201c0c2c70003008070b80458007000fc120703004444370003012040392c024a700078080703004420070002408011809c420070003008070300492007000245a0703004422b7000fc12040380460437
  | 7, 0, 4 => 0x301204030044e1c70003012040395402007000242a040380460007000242a0403950020070003012040394c02007000983a070300458007000d818090200c0c017000d8120403808024370003008020089c5800700030120403818a400700024080703004a200700024083b030044200700030120403818a0007000301e0703004441370001c0c01110b0420070002408390300442007
  | 7, 0, 5 => 0x3012071e804440070017c080703004bc00700030120403818ba007000d81204030044e21700030b8040381802007000301607030044400700030080703004581c70016c1204038080200700024080703004b4007000301204038c8020070003016040380460007000242a07030044400700030120403004b200700160120403818020070015cac0703004420070003012071700444007
  | 7, 0, 6 => 0x30d0040381802007000306a09020184e0070019c6c090201c04017000300a04018180200700030120401808020070003008660381802007000301204038380200700194080703004c80070011c6c090201c0c2170003012040398c02007001880a040385c020070002408070b804420070003012070308800617000d80807030045821700030c0040381802007000d818090201c0c4d7
  | 7, 0, 7 => 0x301207009b844007000301204038089a007000240806140044e007000d8186d048100e067000d8180b0201c0c017000301204118044e0070002408020089c420070003008073600458007000d812150201c0c017000306a040381858007000fc12040380802437000d818090201c5c0170003012073580444007001a818090201c0c01700030120427004600070002408070100400697
  | 7, 0, 8 => 0x11c18090381844007000242a0403808020070003c2a04038180213700024e0040381802007000100e2e008b0420070011c18090201c600070003012071b8044400700024080703004421c7000d81809021bc0e067000100e06140045800700024082e0089c420070003008071180458007000303c040381802007000d818090201c7a017000301e040380802137000100e02008b042007
  | 7, 0, 9 => 0x1886a050201c0c007000d41204038184200700030120403818f4007000d818090201c026e7000d8180903804602270003016043c8180200700030120403004f000700024ee04038180243700030120403818ec0070003012043a8180200700024080703004e843700030e6040381802007000301604038080200700030e40703004e2007000d81809021380c017000d818090201cd6017
  | 7, 0, 10 => 0x1880a040380460007000fc1204030044e43700030080303004580070003012140380460007000100e02008b00043700030120403804fe0072d82408070300400438000301204270080200700024080711804420070003012043f0180200700030080703004fa007000d818090201c6e01700030120403818027c700030120724004440070002408020089c0043700030120403804f6007
  | 7, 0, 11 => 0x301604039ac0200700030700403a18020070003012044281802007000301e04030044e137000100c01138b0420070003012070314044007002100a0403818020070003012071200460007001880a070300444007000fc080703004584370003012044181802007000983c1d038180200700030120403a08020070020418800201c0c0170003068090201c0c007000301207268c044007
  | 7, 0, 12 => 0x3008071700458007000d818090201d1401700030120403818021c7000242a04030044e00700030120444818020070003110040381802007000301204170044e0070011c18090201c04007000301204270f402007000d88c0c048100e067000d818090201c90017000301204030050e0070003008070313458007000303c0403818021c7000301e04038dc021370003012070314844007
  | 7, 0, 13 => 0x238120403818020070003008071e80458007000301e040392002137000d81809038900c0170002408071180400437000d818090380802227001880a04018180200700024080303004420070003012041e8044e007000d81809038189a227000301204038051a007000d8c4050201c0c01700030120403818028c70022c120403818024370005408070300458007000d818090a01c0c017
  | 7, 0, 14 => 0x301207011344400700030084e0300458007001880a04038080200700030ac07030052600700024080703005246970003c080703004421370003008073580458007000303c0403804600070002408070313442007000242a04039200200700030122d03804602b70003012140380802007000301e1403818021370003122090201c0c00700030120403a40020070003012044781c0c007
  | 7, 0, 15 => 0x240879038a00200700030129703818020074b024080701004004380003012041b8044e0070003012041d80460007000300807009b8580070002408071700442007000300e0118088580070003012041c80460007000d818094a8100e067000242a1403818020070025012040c818020070003012071200802007000303c070300444007000301204009b84e0070003012011809c44007
  | 7, 1, 0 => 0x301204038194200700030120403819400070003012040392c029f7000301204038193c007000240807030053a0070011c1804038185800700030ae5603804600070002408071e8044200700024089c03808020070003008071b804580070026c120403818020070011c1809020184e0070002c0807030044200700098121d03818021c70026818094c81c0c0170002408074c00442007
  | 7, 1, 1 => 0x3012070b80444007000d8180703004442c7000d81809020e40c017000314a0403818020070003012040381802a470003012a303818020070011c6c0c048100e307000301204240044e00700024084e0300442007000d8180403804602c70002408073580442007000d81809030044e227000301204038187c007000d8181e0201c0c017000d8180902004602770002408a20381802007
  | 7, 1, 2 => 0x303c040380802007000301283030044400700030122d03808022b7002b40a0403818020070003008ac0300458007000240807009b8420070003012040381802ab7000240e011808842007002a8180f0201c0c017000301207030055200700030120403aa0020070003008072400458007000314e040381802007000d81809020ec0c017000301204038194c0070011c6c0c0481c0c227
  | 7, 1, 3 => 0x19c12040380802007000300e0200888580070003012041c80802007000301e041c818021370011c12040381842007000300e062688858007000301204038196000700030120457818020070002408071b804420070003012020089c44007000301204038055c007000302807030045800700098121d0380460007000d818572b01c0c01700024080701004862b7001880a04030044e007
  | 7, 1, 4 => 0x2d818090201c0c017000303c04038f402007000242a040381802007000300807030056a007000d812040380460217000301204038b8020070003012040185c0200700030120703004441c7001880807030056800700030080703005661370003012040381964007000d818090201c2e017000243a0703005620070003012041d8080200700030120403804601c7000300e240300458007
  | 7, 1, 5 => 0x303c042701802007000d8180403808022c7000306a090201c600070003012040381800617000d84c090e81c0c01700030120403ae4020070003012b80381802007000d818090200802277000240807240044200700030da090201c0c00700030120403a6002007000d8120703004442170003012140392002007002dc1204038180200700030ae560380802007000242a041c81802007
  | 7, 1, 6 => 0x3012070300588007000240e0626888420070003008070300586c270019d82090201c0c0170002408076000442007000140807030057e0070002428070300442007000301204038197c007000317a5603818020070011c6c0c048100e027000306a09038184400700030120403805780070002576070300574007
  | 8, 0, 0 => 0xd818090201c04010040001809638100e06008020000c0782408390300401000060100e06008b0c8008000301204038190c010040001204038180222108020000c048100e0600b180100006024089c03818020080000018090201c026e003800000c0481c023011001c000c1a8240a040381801000130240807030044200806258120403818020021c80018090201c0c01628020000c048100e2e03004010000602408070300524008
  | 8, 0, 1 => 0x3008cf03818022c00400018090201c0c0161802000ce060240e0600888010000602408070300400cd800030120503818022200400018090201c0c01003320000c048100e0600b2c010001b0fc18090201c0c0180018812050201c0c01004000004706024080703001c000c048140807008c00100006328120403818020080032418090201c0c0100400018090201c0c015980200009640100e060088401000000301204038dc02007
  | 8, 0, 2 => 0x30e40403818022c00400018091681c0c01110020000c048100e3703004010000602408d20381802008000fc18090201c04010040006c0c608240807030060000c048b40807008c00100006024080703004862b80018818090201802270040015a0c048100e0600802000d10602408070300401000000d81809038180222700030120403b400c0100400018091681c0c01000ae000001b03012040380460e004b02408070300442008
  | 8, 0, 3 => 0x30120703004440009c000000c0481c0c4d11001c000c1c0240e060088801000001880a04038180200700098181e0201c0c010040006cce060240807030060000c048100e01180002700033830120403818020080000018090a01c0c010038006c0c048140807030060000c04b5808070300401000408d818090201c0c0180003012040381802d5004001a80c048100e060080200062060100e06008b0010000634c12040381802008
  | 8, 0, 4 => 0x30121e0201c0c010040001809028100e020080200036060245a0403818030000602408070300400da8000d8180403818022c00400018d9048100e06008020000c048100e060080095000048100e0600884bc008000d8180902018022700400018090201c0c016c0020000c04810f207258040100006024080703005ae008000001809038900c0100380018043c81c0c011600200000060240e020088800e001b03012800201c0c018
  | 8, 0, 5 => 0x26818090201c0c010040006c0c048100e060084e0000c048100e011808401000060240807030057e008000d81838048100e0600c001280c0481c0c01110020000c04811be070300401000060240807008c0580080003012770201c0c01004001bc0c048100e06008020000c048100edd03004010004a030120403804600080003012046e01c0c0100400018090201c0c013a002000db0602408070300401000238d818090201c0c008
  | 8, 0, 6 => 0x3012047201c0c010040001809020740e01180020000c2b824ac0703004010001f8301204030044e0080002408790381802210040004c0c048740e06008020000c0201dc606008b0010000602408e2038180200800030122d0201c0401004001c20c048100e0600802000e006024080703004010000602590043c81c02008000301207030044421004000003606024080701005c0062048100e060088401000060240e060088858008
  | 8, 0, 7 => 0xd818090201c0c01164000180f0481c0c01110020000c048100e0600b9c010001b024080703004420080003012040381802e600400018090201c0c01320020000c0481c0c011131801000000303c0403818020070000018090200460270038006c94060240807030060000c048100e02008002700000030122d03818022b7000301e090201c02300040007e0c0201c0c01160020000c04b940807030040100006024080703004001c8
  | 8, 0, 8 => 0x3012040381802ec00400018090201c0c0149802000260602408070300439000048100e06008840069800000180703004442c00380018097401c0c01110020000c04810ac07008c001000000300807008c0580070003012eb0201c023000400018090201c7806008020003606024080703004430007503012040381802008000e818090201c0c01004000000c04818022711001c000c04ba4080703004010000602408e80380460008
  | 8, 0, 9 => 0x3012ef0201c0c0100400018050201c0c01160020000c048100e02008b00100000030ae560381802007000d81809020740e0600c001280c048100e0200802000ce0602408060089c01000458301204038180200800030120703004440021c00018090201c0c01770020000c048100e0600978010000602408cf038180200800030120502018022700400018ed048100e06008020000c0201c0c01161c401000060240807008c000438
  | 8, 0, 10 => 0xd81809021580e0600c0001809390100e0600802000001b03008070300458e001b03012eb0201c0c018003246c0c048100e0600c0001857048100e01180020000c048100e0614004010000602408070300568008000d81809023a00e0600c0007e090201c0c01108020000c048100e0600801e1000000d8180902018022770003012040380802210040006c0c07824080703006000ce060100e06008b0010004a03012043c81802008
  | 8, 0, 11 => 0x305a0403818022c0040006c0c048100e060090e0000c0481c96060088801000060240807008c0002b80003012040e81c040100400000090201c023010801c000c790240807030040100004aec080703004420080003012047881c0c0100400018570481c0c01110020000c048b408060089c010000011c6c0c048100e06700024080725818500100400018090201c5c0110802000940602c08070300401000060244a040381802008
  | 8, 0, 12 => 0x30700403818022c004001280c048100e6b0080200000130243a070300400e000602408e8038080200800098180903818022200400018090201c6e010004e000d11b03012040381803000000301204010044e007000d81809022640e0600c00018090201802270004e0000c048cc080703004010000603c1204038080200800031e6090201c0c010040004c0c048100e01180020000c1c02408060089c01000000240e060088842007
  | 8, 0, 13 => 0x338120403818022100400018090381802220036a0000c7a02408070300401000078242a0403818020080009818096401c0c0100400018090201c0c015880200009028100e060088401000060e012040392c02008000300a042b01c0c010040001809021580e020080200000060100e02008b000e0006025d60403808020080003012040c81c0c0100400018090201c0230110020000c0201c0c0116000270000616c12040381802008
  | 8, 0, 14 => 0x312c090201c0230004000180403818022c0030a000360602408070300457000000d8120403818022170003012f70201c0c0100400018090201c0c01001a60003f048100e0600800870001b03012040392c0c0180019c6c0c048100e0600c001ec0c048100e06008020000c04b200e06008880100006024080701004004380018818090201c2e010040006c0c2b824080703006000000602408070300438e000602408077a81802008
  | 8, 0, 15 => 0x194180403818022c00400012047c81c0c01108020000c2b824080701004010001b03012040381802228000300807030045821004000000c1a824080703001c000c048100ee30300401000063e012040381802008000301e0403818020009c000122d0201c0c01108020000c4b0240e0600888010000602408060089c42008000d84c0c048100e0600c001280c0201c0c01160020003f06024080703004870000602408060089c58008
  | 8, 1, 0 => 0x30081d03818022c00400018bd048100e06008020002606024080701004010000603c1204030044e0080003012bb0201c0c0100400012050201c0c010010e0009a1b03012040381803000000240807030a0020070003012150201c0c0100400018090201c0401000ae00000048100e020088400e001b03012c80201c0c01800030120403818024f00400012040381802210004e00038048100e0600884010000602408070300400fa8
  | 8, 1, 1 => 0x301204030044e0021c001020c048100e0600802000090201c0c01160840100006010ac07030045800800031d60403818022c00400128090201c0c01108020000c023a00e06008b00100006304120403818020080003012070300444ec004000000c02018022716001c000c048100e0200888010000603c0807030045800800031f6090201c0c010040006c0c4b02408070300600000048100e2e0088400e002f82408070300442008
  | 8, 1, 2 => 0x120403808020021b8001204038b80c0110802000090201c0c01490840100031030120403804600080003012ff0201c0c01004000180f048100e48008020000c04a000807030040100006258120403808020080003012040381802007f4000180403818022c0010e0000c7e82408070300401000060100e0600b0c580080009818090201c7a01004001f80c048100e0600802000090201c0c0110ae8010000603c12040381802138
  | 8, 1, 3 => 0x1204030044e210038001809168107606008020000c2b8100e06008b00100006024084b030044e0080003c1204038180221004002000c048100e0600802000001f82408070300486e0006024080703004009f8000301e090a01c0c010040001857048100c0113802000aa0602408070300401000048103a070300442008000981809021380c010040001809058100e06008020000c42024080703004010003103012070300444008
  | 8, 1, 4 => 0x3012040381802008140006c0c0481c0c011100200036060240807008c001000060100e06008b0002b80003012e8038900c01004000000c078100e060084dc0009021580e060088401000130301204030044e0080003013010201c0c01004000000403818022c10801c0009758100e060088401000000301204038189a00700030080725818022c00400012047401c0c01108020000c04811f207030040100006024f2070300444008
  | 8, 1, 5 => 0xd81809021e40e0600c000000c058100e0600801c000c048100e060080185000060259004030044e00800030080703004442c00400000090a8100e0600801c000c04c1808070300401000000301204038b8020070018818090200c0c010040001809024140e06008020000c2f82408070300401000048100e0600884004380003208090201c0c0100400018090201c0c010040e0003631030120403818030001303008070300458008
  | 8, 1, 6 => 0x90201c0c0110800570001f830120703004440080042418090201c0c0100400012040392c0c01108020000c4b0100e06008b0010003283012040381802008000fc18090201c0230004000c40c028100e06008020006206024080701004010002b824080703004420080003210090201c0c010040007e0c048100e23008020010706024080703004010000632008070300458008
  | 9, 0, 0 => 0x62581204038180200806025900403818020080602408070300444008130301204038180200806024080703004002b8000240807030044200706024080725818020080615c1204038180200806024080703004004380602408560381802008000300807030045800706025d60403818020080602408e80381802008000301204030044e0070603c1204038180200806024081d0381802008
  | 9, 0, 1 => 0x60240807030044200806024080703004580084a0301204038180200800030120403808020070602408070300400138060e012040381802008060245a040381802008000d818090201c0c0176703012040381802008060240a040381802008000301207030044400700030120403804600071f830120403818020081b0301204038180200806024087903818020083103012040381802008
  | 10, 0, 0 => 0x3012040381802007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x7f81f8fc00fc3fc1f8007e7e000e3c38e371c0001e1ef3fe3cf88000000000000ffff000000000001e03f0003fe007e007ffc00ff00ff00007f80000000fc3fc1f8007e0000000000000000001e1ef3c0000003c0199b0036de38cccce59cd95b7ffffffffffff8000000000000000
  | 0, 1 => 0xffffffffffffffffc000007fff80000fffff000000001e1ef3c000000007ffff800000000fffffe0001ffffc0000000007fffffffff00000000007f8000003fffc00000007e000000000000001f80199900398036c007ffff80000ffff000001fffe01e000fffc01fffe007ffc0000ff00
  | 0, 2 => 0x1c7870000000003c3de7fc798000000000ffffffffe0000000003ffff8000000000ffff000000000001e03f0003fe007e00000000ff0000001ffffe0000000000000000000000000000000000001e1ef3c000003fffffff800000000fffffffffe00003fffffffffffffffffff000000
  | 0, 3 => 0xfff800000ffff000001ffff8000000fc00000001fffe000003fc0003c00000000000fc00fff800000001ffff0003fe000000000000000000ffe00000000000000000007ffffff80fc000ff80007fe000ffc03fc0000000000000003f0fff7fe0000000000ff03f1f800007ffbcf0000fc
  | 0, 4 => 0xffff807e0703ff03c03e07ff8181ffffc000ff801fffffffffffc03ffc00000000000fc00ffff9e000001e03f0003fe0000007f80000000fc001c7871c6e380003c3de780000007f03fff007fe07fe000ffc03fc00007fffffffff0000000001ffffffffc00003ffffffff800000ffff00
  | 0, 5 => 0xffe3878e00003fffc3c218038600000fffffffffe0001e1ef3ffffffffffffffffffffc00fff801fe01ffffc00003ffff80007fffff0000fff01f8001ff00000000000000000007803336006dbffffff9ff39b2b6fff8000000000fffffffffe0001ffffc0000000000000787bcf000000
  | 0, 6 => 0x1fffffc6e380003c3de7fc79f10000000000001fffffffffffffffc3c0199b0036dffffccce59cd95b61e00ffd801b6ffffe6672ce6fedbffff8001ff003f003ffe007f807f800fffffe371c0001e1ef3fffff880071e1c71b8e0000f0f79fffffffffc70f1c7238ffff878430070c1d
  | 0, 7 => 0xffffffffffffffffffffff80000007f03fff007ffc719999cb39b2b6c0070000718000000f0f79ff001c5ffc00000000001f87f83f000000000007f81f8fc00003fc00000007e000fffffffffffffffffffffffffc0001fe07e3f003f000000001f800003fffff8dc77ffff87bcfffffe2
  | 0, 8 => 0xf00666c00db7fffffffffffffff87803336006dbffffffffff9b2b6c007fffffffff0000000001f1e7c41e00ccd801b68000000000000000ffe00000000000000000000000007ff0000000001fffffff000000003ff81ffffffff0000fffffe01fffe003ffffc01ffffff800000ffff00
  | 0, 9 => 0xffc001ff807f8000000000fc00007e1fe0fc00003f03f81fff803ffe3ffcccfffcdffb7ffff00fc0e07fe07800000ff0300ffffffffffffc0003c3de7fc79f1000fffffe371c0000000000000003ff800007fc000000fffffe0001fe0038f0e38dc70000000000f8f300
  | 0, 10 => 0xf01fffffff003ffffffe007fffff800fc00000001f800000003fc00000071e1c71b8e0000fffffff1e7fe000000000000000000000000000000000000000000003c3de780000007f03336006dbc7ff999fff9b2b6c007fffffffff0000fffffffffffe1e00fffc01b6f1ffe6672ce6ffdb
  | 0, 11 => 0x1fffffffffffffc000007fffff800fffff000000000000003fffc003c0199b0036de3ffcccfffcdffb6003ffffc0e07ffff800000ffff030000000000003fffffc1f8000000000fffffffffe0000000003fffc03fffe01f80000fc0f00f81ffe06000000000000007ffffffbff000000
  | 0, 12 => 0xffe0000000003fffffffffffffff800fffff0000007e0000003e3fc03ff800007fffffffffffffe0001ffffc00000000000007fffff000000001c7fffc6ffc0003c3de7fc7ff17fffffff00001fffffffffffffc003f81fff803ff0000000000000000003fff0000007fff800000fffc00
  | 0, 13 => 0x3f003ffe007f807ffff0000000001fffe1e10c00000003c0199b0036dffffccce59ffffb6000000038dc70000787bcf0000e200007801c0e000003c3de780787000003fff007fffffffffffffffffc007fffffffff0000000000000000003ffffc00007fff80000000fc00
  | 0, 14 => 0xffffffffffffffffc0000000000007803336006dbc719ffffff9b2bfc0001fe07e3f003f0ff07e001f9f80000000000000000000000ffffff001ffffe00003fffc000007f80007fffc000ffffff801fffffffc03ffc0000007fc000000fff8000001ffffc0000000007e007fffcf000000
  | 0, 15 => 0xffe00000391c7fffc3c21803860e80003ffffc7fe07e1fe0fc003fff3ff800007e3f00000fffffe0001f9ffffffffffff800000000000ff00ffe3878e391c7fffc0000003860007f03336007ffc719999fff9b2b6c0071ffc7fbfe03f0fff7fff1fffdffff00fc0e07fe00007c00ff0003
  | 1, 0 => 0xffff800007003f03c03e07ff8001800fffff000000000000003e3cc000001fe07e3f003ffff07fe01fff9fffffffc00007fff800000ffff0000007ffff8fc00ffffc1f8007ffe000fffffff7fc0001e1ef3fe3cf88007ffff80000fffffffffffffffe0000000000007fff800000ffff00
  | 1, 1 => 0xf00666c00db78ff3ffffff3656dfff0000000001fffffe0fc0000003ff8e0000e400ffff0f08600e003bffffff03fff80000000000000000ffff8001ff003fffffffff80000000000000000000001e1ef3fe3cf880001fe07ffff03f0ff07e001f9fe0038ffe000007fff800000f8ff00
  | 1, 2 => 0xf01f8001ff003f003fffffff807f800ffffffc7e1fffffe0fc3fffff03c0199b0036dff8cfffe59ff95ffffc0ff03f1f87fffffffff00fcfc0fe0000000ffc0000001ff8000007fffffffffffe0000000003fffffc3c0199b0036dfffffcffdfcd95b6003ff0ff8fc78000787bcffff3e3
  | 1, 3 => 0x1c7ff1feff800000000000000007803336006dbffff9f9cf39f3b7c007fffffffffffff0f0861ffffffffc0000000007e007ffc00000000ffe0000000003ffffc3de7800000780fc000ff801fffffffffffffffc000000000000fc00fff801fe01fe003fffffffff8000787bcff8f3e2
  | 1, 4 => 0x1ff87000003fffc000007ff98007f033f7006fbc7ff999cf39b3b6c007ffff80000fc00000001ffe601fffff0e3ffc70000000000000000f01f8001ff003f03fffe07ff81fffff000000000007e1ffeffc0000003c0199b0036de38cccce59cd95b7e1ff3327fe4900001998d3193524
  | 1, 5 => 0x7f81f8fc00fc3fffff807e7ffff1c3c71c8e3fffe1e10c0000003fffe00000000fffffffffffe000000000003f1f800007f83f00000fcffffffffff0000000000000000007ff00000ffffffffffffffffffffc3f81fff803ff03ff00000001fe000038f0e3ffff8000787bcff8f3ff
  | 1, 6 => 0xffe0000000003fffffffff83860e8000000000001fffffffffffc03fffffe01ffffff0000fffffffe07ffffffffffffff80007fffffffffff00000000000000003fffff80007f87803336006dbff1f99fcbfff2f6c0001fff803ff000000000001fe001e00ccd801b6f1c666672cffffff
  | 1, 7 => 0x1ffffc00000000000007f87803fff007ffc719999cb39bff6fc07e0007fc00fffffff801fe01ffffc00f0070387fff878430000c1cf01fffffffffff003ffe007fffff800fc000ff8000000000003fc03fc0071e1c71b8e0000f0f79ff1e7c5e03f0003fe007e007ffc00ff00ff
  | 1, 8 => 0xf01ffff1ffffbffc3fffffffffff87f000000000007fe000ffc000003ff800000e47100000f086000003a1fc0fffc01ff81f80003f000fc00ffffffffffffc0003fffff80007ffff00000ffffe0000000000000000000000000000fffffffffe000000003ff0e3ffc70000787bcffff3ff
  | 1, 9 => 0xffe07f81ffffc0fc3fffff807e7ffffe3c38e371dffffffffffe3cf8bfffffff800000000000000000001e03ff0e3ffc70000000000000000001f807e0703c0000000007f8181f80ffffffff1dffffffff3ffffffc0071e1c71b8effffffffffffffffe03ff0e3ffc77e007fffcffff3ff
  | 1, 10 => 0x3f03c03e07ff8181800ffc38e371df801e1ef3fffcf88000e1e38e47100000000000e183bfffffffc00007fffffffff000000001c7871c6e3bffffc3de7fc79f1000e3ff80000007e0000003e3fc000001fe07e3f0fffffffffffffffffff8f0e38dc70000787bcff8f3e2
  | 1, 11 => 0xffe07f81f8fc00fc3fc1f8007e7e7ffffc38fff1dffffffffffffcffc007ffff8000003f000000001f800003ffffc00007e00000000ff0000ffffff81fffc3ffffffffffffe7f87f03fff007fe0000000000000003c07ffff80000fffffff801fffe01ffc000000e078000007c0f000003
  | 1, 12 => 0xffe3800e01007f03c002000380008000000000001fffe1e10c01c30740071e1c00000ffff000001f1e601fffffffffffffe00000000ff0000fffc7871ffffc0003ffffffc79ffffffffffffffff801fff000000003fffffffffffffffffffffe01f9f9ffffffffffffffffffffffff00ff
  | 1, 13 => 0x1ffffe00003fffc0000000000007f003c7000e207fe0000c0003000007ffffffbfefffffff7fffffffc0000fffc000001ff80000000ff00f01fff81fffc3ffc3ffff87ffe7fffffffffe371dffffffffffffff8bc07ffffffc00fc00fff801fe01ffffffffffffff81f87f83f000fcfc
  | 1, 14 => 0xffffffffffffff003fffe7fff9ffffffffffff801ffffffffffffffffc07fe1c7ff8e0000f0f79ff1e7c5e03ffffffe007fff800000ffff00fffffffffffffffffc3de7fffff10000000000001ffffe1ef3c000003ffffffffffff03f0fff7fff1fffde03ffffffe000000000000000000
  | 1, 15 => 0xfffffffffffffffc3ffff87ffe7ffff03fc0fc7e00000000000000003c00000000000fffffff800000001ffffffffffffffffffffffffff00ffffffffffffffffffc1f87ffffe00000000000000000000000000000007fffffffff03f0ff07e1ffffffe03ffffffff87ffffffff0ffffff
  | 2, 0 => 0xfffffffff8fc3ffffffffffffffe000ffc3800001f800000003ffcc00007fffffe3f003f0ff07e001f9f80000ff03f1f87fffff83f000fcfc001ffffff8fc00000000000000007ffe3c38e371c0000000000000003c071e1c71b8efc00ffff9ff1e7c5fff8ffe3fdff7ffffffffff8fffe
  | 2, 1 => 0x3fffffffffffffffffffffff1e7c5fffffffffffffffffffc00ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x42497f81f8fc12fc3fc1f815fe7e109e3c38e371c492be1ef3fe3cf8a224955680000ffff55528aa14601e83f554bfe92fe907ffc00ff5cff42497f81b0b412fc3fc1f815fe361098282882514492be1ef3d428c007c1399b12f6de38cccce59cd95b7ffffffffffffc9255556ba840093
  | 0, 1 => 0xffffffffffffffffffffffffffffd4dfffffca5156dbfe1ef3f528c02227ffffa4000924a000001080001ffe4aab6496d7fffffffff50a300889b7fda90003fffd554a2bdffb64a0fd5526da4bfa41bbb003fd73fe227ffffa4000ffff55528bfffed9e824000248007e907ffc00500000
  | 0, 2 => 0x213c787184a289257c3de7fc79b044492aad25a4bfffeaaa515428e4fffc9556c92dafffffffffea14601e83f554bfe92fe907ffc00ff5cff889ffffe9000249280000042000075f92aad925b56dbff5effd428c01ddb6aa96d2da0000aaad755eb8d8001b5549b692b6daaaa945d4a393
  | 0, 3 => 0x837faaa490b6bf4815555d7fae36444fffff48001fffeaaa517fffdb3d04800049000fd20fff800a00001ffffffffffffc9255556ba840093fff2555b24b6a492aaab5d15ae367a0fd552ffa4b212b555516128e4d8dc1554492da6ff5fff7fea14600c6f2ffa3f9fd37fafffbff7bfffc
  | 0, 4 => 0xbdb6807e0703ed03c03e07ea0181fffffffffffffffffffffffffffffd4c94144928afdb5ffff9ea14601e83f554bfe92ec907fd400af5cff213c7871c6e389257c3de7e851c105f02aad005b405be000ffc028c000036aa936d2500000000015eb9feeec00002dfffb6daffffff7bffff
  | 0, 5 => 0xdec3878e301436da83c218038606109efd7aeff5e492be1ef3fffffffffffffffffffff6afffd75feb9feeec00002dfff80005556ba000093f41faaa5ff4964002aaa00420049efeb7bbfb5ffbffffffbff7dbaf6fffc9556c92dafffffffffea14601ffe4aab6496d5b6ffd7fff50a300
  | 0, 6 => 0xa9bfffffd6e3adb7fc3de7fe79f10000000000000db6aaaa515effdb27e5bddf92f6dffffdddedbedd7b73f3ffffdb7b6ffffeeef6dffffffffffffffffffffdabfff5d7fae7f909efd7aeb71c492be1ef3fffffb884f1e1c71b8e2495f0f79ff7ffddbd870f1c7238edb5078430070c1d
  | 0, 7 => 0xffffffffffffffffffffffea51c98ff27bbf25fffc79d999efb9b2b6c84f1e1c71b8e2495f0f79ff1e7c5ffe4aab6496d6dfd7fd7fa00a00042497f81f8fc12d83fc15815ae7e0006d5526da4adb6aaaa517fffffd0925fe07e3f04bf0ff07e057f9f9537fffffadc77ffffafbcfffffee
  | 0, 8 => 0x1f04e66c4bdb7bef7777b6ffffff8f82733625edbdf7bbbbdb7dbaf6c0036aa936d25000000000158a1e73f2deefc97b6c925444628840093fff2555b24b6a492aaab5d0000007ff92aad925b5fffffffffd428c01dd800005bfff0000aaad74000127113ffffd20007fffaaa945ffff6c
  | 0, 9 => 0x254000a28051802124bfc0fc7e097e1fe0fc0aff3f07f93ddf92fffe3dfcccfffcdd7b77b6d00fc0e07da07807c0fd40303ffffffffffffedb7febffffe79f9d4dfffffeb71d2495414a2a100209dd800005bfff0000aaad740001264278f0e38dc7124af87bcff8f3e2
  | 0, 10 => 0xfc9fffffff497ffffffea2ffffffc00fd55248001fa40aaa003fd71b084f1e1c71b8e2495f0f79ff1e7c44260a0a20945124af87bcf50a300a9b2555b04a2adb7fc3de7a851800ff27bbf25fffc7bf999fff9baf6c0036aa936d2500000000015eb9fe3f09eefc97b6f1efe6676de6ebdb
  | 0, 11 => 0x889ffffedb497fffd554a2ffffff8006d552480000000000002bd71b07c1399b12f6de39dcccedbcdd7b7113ffffd2602ffffaaa945ffff6fcad2555b20b43fffffd5faa851800006d5526da4a0000000002bd73fef6da01f8100ab40f00f81fa80601d7e4aab6496d7ffffffbff50a300
  | 0, 12 => 0xfff2555b24b6bfffffffffbdffb6444fffff48001fffeaaa517fffdb3ffc9556dbffffffffffffea14726eec00002496d00005556ba000000213c7871c6e389257c3de7fc79f17fffffffda5b5fffffffffffffdb07f93ddf92fff824a888d75080127113ffffd20007fffaaa945ffff6c
  | 0, 13 => 0x1404a2244b497b483776007fae7fef610285100a1b6d41e10c00000007c1399b12f6defbddddedbfffffe4260a0a28dc7124af87bcf50a38221387851c4e289257c3de7bc79f00000000000000db6aaaa515effdb00036aa936d250000000001080127113ffffd20007fffaaa945ffff6c
  | 0, 14 => 0xffffffffffffffffffffffea51c98f82733625edbc719999cb39b2b6f2b6dff6fe3f0dbfaff07e057f9f800000000000000000000002b5c6c889ffffe90003fffd554a2ffffb67bbfd552ffffffa41fffaebfd73fdd0000005bd250000aaa800000127ffe4aab6496d7fffffffff50a300
  | 0, 15 => 0x56400000291c524803c21801860ea124bfc0fc7e097e1fe0fc0aff3f1dd800005b3fa0000aaad74000121ffffffffffffc9255556ba840093dec3878e391c76da83c21803860e8fb2733625fffc719999efb9b2b6d8df5ffc7fbfe6ff5fff7fff7fffd7b6d00fc0e07da05007c0ad40003
  | 1, 0 => 0xbdb6807e0703ed03c03e07ea0181c44fffff480016dbea0a517f3cd810925fe07e3f04bf5ff07ea57fff9ffffffff696d7fffffffffffff6c4ac97fdbf8fc12ffffc1fa95fffe75ffffffff7fd6dbff5effff3cfca227ffffa4000ffff55528bfffed800000000000036daaaa9457bff6c
  | 1, 1 => 0x7f74f77d6ffffbff7ffffffb75edfff92aad925b5fffffffffd428c037b0e1e38e471db6a0f08600e183bffffffffffffc9255556ba840093ffffffffffffffffffffffea51c99098282882514492be1ef3de3cd810925fe07eff54bf0ff07e057f9ff113efff520007fffaaa945fbff6c
  | 1, 2 => 0xf41faaa5ff497f483ffe007fae7fe56ffffffc7e1fffffeafd7fffff07c1399b12f6defacddde59ffbdfffff6ffb7f9fd7fffffffff7bfffc0360000000b6800000015d0000007ffffffffffff2495555aeabd73fefedbddfd3feffffffdffdfedd7b64279f0eb8fc7924af87bcffcf3e3
  | 1, 3 => 0x637d7ff1feff80902aa95d4000490f82733625edbd7599b9cb39f3b7c0036aa936d2549200500015eb9ffffe4aab6496d7fb57ffeba500000fff2555b24b6bfffffffffa851807a0fd552ffa4bfb6bfff517fffffc0000000000006d20555000f6b8d8427bf5ebbfd7924af87bcffcf3f3
  | 1, 4 => 0x889ffffe90003fffd554a2ffffb60fe273b725efbc79d999cf39b2b6e227ffffa4000ffff55528bfffed9ffffffffffffc9255556ba840093f41faaa5ff497f497ffe02ffaffffff92aad925b5fffffffffd428c027e5bddf92f6df3ceccce59cd95b6c0d2110368490000111092091424
  | 1, 5 => 0x42497f81f8fc12fc3fc1f815fe7e6f61c3c71c8e3b6d41e10c0100047fffffffed2dafffffffffffffed884925503f1f824907f82b02b5cfcffffffffffffe492aaab5d420049bbb00000b7ffedb6bfffffdeffffc2f81556802da02df0007fe0146004278f0e39fd7924af87bcff8f3f3
  | 1, 6 => 0xfff2555b24b6bfffffffffa9d7860000000000000db6aaaa515effdb1dd920095bfff0000aaad75080126eedb554bffff80005556baaf5cff00000000000000000000000000000f82733625edbcf1b99bcb7db2f6c00000000000000000000000000003e09ccd897b6f1c666672cefdeff
  | 1, 7 => 0x4b4940000000000000498f82733625edbc719999cb39b2b6ff27ffffffd25fffffffa8bffffffbd860f1470386db5078430030c1cf41faaa5ff497f483ffe007fae7f8006d5526da4a0000000002bd73fea6f9f5ef1b8eb6dff0f79ff1e7c5f93ffffffe92ffb57ffc00ff5cff
  | 1, 8 => 0xf77ffff5fffffffd7fffffffffff85f02aad005b405be000ffc028c0159000000a47100000a086000002217c0aab4016d016d0003fa00a000ffffffffffffe492aaab5d420049bbb00000b7ffe0001555ae800024c0000000000006db555528aa14600427bf5ebbfd7924af87bcfffffff
  | 1, 9 => 0x77697f81ffffd2fc3febfd15fe7fffff3ebdf37bdffffffffffe3cf8bfffffffed2da924aaaad75080001ea7ff5ebffd7c80055568a8400930004802403014000000000420001fedffffffff5fffffffff3ffffffc84f1e1c71b8e6db5f5f79ff7ffddea7ff5ebffd7fedaffffcfffffff
  | 1, 10 => 0x901401402a80180509ffd7aeb71dfb6bebef3fffffb800060a10642100000000000e183bffffffff696d7fffffffffd4a300a9be7d7bc6e3bffffd7de7fc79f1000ebff848000dfeaaaa517effdb10925fe07e3f06ff5ff57eaf7fff9fffcfaf7cdef5b6ffd7ffff8f3e2
  | 1, 11 => 0xfffb7fdbfcfeb6febfebfd15fe7e7fffffffffffffffffffffffffffe227ffffa4000dbfa5502815ff8d9113ffffd20007fb52aa800ff5c6cffffffffffffffffffffffffffff85f02aad005b40494000ae8000003f27ffffed000fffffffa8bfffed86a4000000e07800000540a000003
  | 1, 12 => 0x9c82800e01006402800200020000800000000000092400a00000c30322279f5ea0000ffff55528bf1e6c1ffffffffffffffb57ffebaff5cff777c7871efffc9257ebffffc79f9ffffffffffffffed5fffaeb50024fffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 13 => 0x889ffffe90003fffd554a2ea518005600285000a004940000c0000003affffffffbfefffffff7fffffffc1100aab40000016f80014500a300f65fffa5fffd7ffc3ffff87ffe7ffffffffffb7bdffffffffffffffbbf27ffffffd25ff6afff801feb9ffffffffffffffedfd7fd7faaffcff
  | 1, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffd4ffebd7ffafb495faff9ff9e7e7f93ffffffe92fffffffd45ffffffffffffffffffffffffffffffffffd4d92aad82515ffffebef3d428c03fffffffffffffffffffffffffffff93ffffffe92c925555400840093
  | 1, 15 => 0xfffffffffffffffebffffd7ffe7ffffdbfedfe7f52495555ae8000243f249556c9000fffffffa8aa14601ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc4492aad0000124940000000000010937fe97eff54bf0ff07e15ff9fffdbffffffffafffffffff5ffffff
  | 2, 0 => 0xfffffffffcfebffffffffffffffe400ffd7a48001fb6aaaa517fffdb32b7fffffe3f0dbfaff07e15ff9f995b6ffb7f1f87fffffabf57bfffccadffffff8fc2492aa81584200487fff3ebdf37bd2495555aea00020bd4f9e1c79b8efdb5ffff9ff1e7c5fffefff7fdff7ffffffffffbfffe
  | 2, 1 => 0x3fffffffffffffffffffffff9e7e7ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 266 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 266 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 266 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 266 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 13
  | 7 => 451
  | 8 => 522
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6e0a7aed24490aab2462eacac8b1057a8926eb77d2c3f8074f618a666280eba57b0e43d4a3f8050499530cd4320af3f04ee6d67
  | 7, 0 => 0x208cfc252086e9f0205b4efb202c095d2014f6c61cbc460c1caf01861cadccc41c1b4f211bf5e1041be8b7041b6db82a1abab82519f6988819c2d8811931313f1919e216190d62d619011df9178e88c9175808f0166030cc165ad6cc15e7beba152e337513db80c4137d159a13525e1412373fbc12344f22120d0f3e1050cf870ddfc2d80c51f0e90c18ba750a448bfe09fcc3120998f6710975d7d209717e6808ff05a5080ed280079c6dbe077787380693111506702c4b053fd13904f27c6e04c274a204bc78390419fa1103fd3d6703b66013039d8bc8038ed979038c13ee032fbc3402d6b5970285c8da0210f54d01c8edaf01c0a2e7014b17eb00e34541
  | 7, 1 => 0x4128b8583f61959f3f0ca2f23c1464d73b8dcaae3a5f686b3927368d386bca8c36e9b4de367e9fd23652973f365233a235d2ac593580e82b342ef2dd33a2557d32efd1de32607e9c3233e70f31fa49f931d1dc0f31b1172130e893b330be63352f4f3ae72eecde952e4893422e2d98992dcabd7e2d8fa4172d62ead42d36a8552cb24ee02c46766c2be83dee2bc41b672b92157d2931c02928fb3b4428a985ec28727a44283e12892822d25f278b7ca527848d5326cf67d32699e792268b5817267858ab265d765725c8bcd825c807b923f4142323bd7fd623aa1506233bb589231151c222ee679722a62f722277646121833ea121811b9d20e5525020b904b8
  | 7, 2 => 0x73631c917318b350722e46e570dfdc7e7047e4446e295eb96de78ef06c543ca86ac05b686989a0f668c920746889e073679e92206770f19464e4a61b63e0daa362d1bbfe62ccf2c46105ed17603d677f5f57bf115ef28c9d5e9287d65e7a48b85e21f32a5e0501665ddd122b5d2738d75cbea7345c5e381e5c19f3645bc1c96e5b4549cd5a3f1ea55a25d20559fde2ca5821f3d657105f8756f8a74456a319c955e5f96d549851f05476faa35442c47554323c2252bede43529eb8124d5727714cdeec904cd089404cafc42b4c940c4e4c1affd44af7ca634a1511f0492d725744a83e89449cab7f446036eb440e2e5c43c3903843c02be141add908413e9ec7
  | 7, 3 => 0x993a630598f6b6c8979656a297047a5c9530b4b194f64d1294b456909254013c919a97cf9113a2ba90faa9728f212ce38e4e612b8d4c72af8bee0bd78b7232308b05909f8afb01f28ac96ee18a6c67b389a81592896d434e88ddddb186a577988698f625868b433b867d885d846c584a846045eb83bdb7d78395fa12836a57f88322bf5c82483f678159c9f080c26a087ff077797f6653577f34ac6f7f16c98d7eeebb767e36f1407e0913087d43dbcd7d3b79e17caee35a7c8e66227b7562417b4e4f277b4e07a07b3c6fc47b2246947b0f8c157a8a32b679a807f878af36c17897571877805b8c768628ac76030299759330d27567283f7415c86473a2ad45
  | 7, 4 => 0xbda6d551bd816734bd67066dbd0f724abb75447abb3418a8b99ec3b6b9375b9fb89a4bd5b7a1f54db7a087e6b78e6097b777c4cfb7599c14b739b4d9b71603e4b5ece8e1b5ae0107b5a4d64fb5179399b4acccbbb3a760c3b398956eb34a013ab2df2d80b2b73e45b1935d20b119431bb00e470fafbc9eafaedc33f9adc0bf04adadf1bbada54cd5acf5c393ac2ccb35a9cc75e1a9430d46a84c7657a78f31a8a6f4aca9a6daaecca5b5c75aa52edc54a3120dc9a2d4b0bba2b7fc6fa2a2189ea17419bfa022a53e9f361b5e9ef5815a9ee8402f9ec2e93d9e6d2d9b9dede79d9d693aad9d1992669beccdd89b8fb2109a71029c99ffa31e99d39a8b998ff080
  | 7, 5 => 0xdc2f9540dc1e7956dc185a64dbef145fdb8b9fa6db57c61adb126aabda706628da222d67da17b84ad9c529f5d98405e5d8c02ba6d7b762f6d74b9fccd739dc77d72631afd723b091d70c6e5bd633f60ad600ba5dd582a74bd4fca1f7d4f9c91cd40fa247d3c8e790d3984e2ad3885ee8d1b12bfdd168923cd0e5cc5ed0e5aa67d02833bacffe75a4cfb91ec9cf1008b0ce85770ace3195c8ce143b7dcdd1fc9ccd679067cd3d5fe9cb7526edcb428ed0c9817139c871f6cbc861f688c81d73e1c7211be5c61e73d1c5ba0898c57678aac4a1cf13c25b691bc219e298c1e6d52bc18604b2c1609695c11c134cc03691f8bfe74d07bf9eb5febf59e20bbddf0d69
  | 7, 6 => 0xff68985bfe6a0aaffd37630dfcef2995fc38c45cfc098cb2fc09642efaa06856fa51a22ff87c35dcf7aedcd5f77c44b8f6be1b59f6ba9977f6819ca5f64e45d9f494a606f2a5904bf264f621f1d963b4f0b138d6f06e3af4f040f900eec41471ee9f484bee936416ee667abeee5ea42fee587d50ed0991efeab87239ea267ae4ea010cc7e95de944e92cd22be8d49d57e7e1bd1ee776c717e6f9eea5e6cc7cd7e4f43369e3d9d697e37b7936e330be7de2e25028e293de15e2269ec9e0f8803fe0d06929e05786c3e02ea024e01c9ac7e0183b01dfcc4edcdfc005fcde635fcdde1a2cf5de0b3602dda7b50cdd99ddf7dd6ea5dadd1950dedd191330dc9f5b07
  | 7, 7 => 0xfffd7593ffdf9f6affb09ff9
  | 8, 0 => 0x17beeb921795e897165c071915ecdf7b1526407d1472a59a143b447a1398ef5013741cbf13172ba7127e0843121250461207000811f56dd811aa665d11337061112dad7010fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0e5a47ce0e0815b50d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c15650958a757089092cb0833f08107db97c806f8520306eb5efe069910f8068a0226066678db05dedabf053879fc05133d1404d92638048b09aa0449746d030b9f2e02b2e7c0029f3d0302364b0c02211b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f321af598315b8c38315793512efb36e42ee480802e5ad0f42dc2dfc42d85324f2c6412602b7606152b6edaf12b57d14a2adb030f2a709c152a4383fa2a03bd0c29c146902993b03c298a64c92946da27292cd5a028f77bf628c7ba9327b71d742788a41f2770017727335ae82629e4ba254a64ef252c39f924ebbc022406283b23d66c0123c8f7f12337f35b22cbe4a522a83ace224ab559209f677720413c611f6c42e51f598dcd1f521a9e1f233dd11dedaf2f1d48f2521d29cf891c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d194af0fa18f6971718d249fc
  | 8, 2 => 0x547a381d53af9a6d52d9dbb35288adbf5169f3c25146eedb50a4bc874fb656414f47666b4f3dc68f4f23b3f54f0b2e724eca5aec4ddd2f934d654bd94d1f0d0a4c976bcf4c197ce34beff0934b8bd0864982a83a48729a874824f9f147fa03ff47aa86504732c7a14719203d462e36a1460f732745c4a49d455186bb44cc331244bce07c43007ac44273a13c41a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3ef803273ebff62d3eaffdf93e95daab3dc259163d5b38783d4653de3d421e443cecc7523c82caf53bef7fd43b6203c23ac240543a5d6d8d39b58883392c4c5d37db8c59378e462f37839df3375cae6736703f8936650291360b2631
  | 8, 3 => 0x768084537610422375a338447583527675799391744b2fc67433b9e77432ac4a74202eff73f2d57473c806ee723112c2722f1a60709f29e06ffb47d66ff842d26fe334a96efb5b9c6def1a866dc9ac696ce1db266c3fb0cc6c2af9786c21c35c6be59fe4698745fb696c7d4d687be4eb686b79bd67c38335679d2e7c670c27f9668492776673a3f3661c891c65a9e55465a07173658d4dec6589e6d0657e3cb1650d0185640b0b2163e0daa3632cf89862e4a824611f4c9560e283725f0070025ec4e5225dfdfb1f5d9313835c99a7b05b642e405b4549cd5abc8ed05ab1743c5aa50f235a04d7e25985c23758d9d4175843cc145709eed657071c3856f6dacc
  | 8, 4 => 0x9575775e93ed392e92e0a5cc92b76c1d920cf37f916cbbed90bdf752904481bd8fac9e2b8dbb17a38d8d8c8c8d6ad0bf8d6196138c564a1f8c11d1b58bd5dd3d8af104c38addefd28abc432d8a80765f89e55ab8891d8b73890870db887d9a7e87d44ae6878f7c00878bfb778754b390866a8faf85618e7785096e75847d64f584515c628245fc6c80f8674380bf2f29808328c38059a252800163fe7fd0a08c7f3218677eb1fcf27e6dab6a7e66cd0b7e22d36f7e1a41d17d7af2fe7cd1c3137c35fc257b34b1e67b0410d47a7d51517a73dcc57a72d59579eed83c79eac4a4796de2c7789c2ad6781b5a2d775fe21d7703944876f5200b76ce8273769239d8
  | 8, 5 => 0xbac7e909ba6412eaba5dd02cba193071ba0d321fb94a71c2b917cd8fb91526ddb77b7096b7304f88b6b87180b5f3d32ab359fd8cb2b08fa7b21132e4b12b8a76b0ba412eb07988ffb066533bafe6373aafb0dd90aec60e88ae42d19aae320383adeac070adb40031ac905a35ac6a2aeaac0707d9ac03c689abd1ae2fab8343f3ab31a285aae6729ea9dcb0daa87d0737a854886da8249728a7b45779a787170ba7325707a51d260fa443ceb6a2bcd0bba1f939249f7083209f665d639eb37de09eb0b8559e7fde839e6b37349d99e6009d7dd3be9c2db8489af4a6149a6fb1559a24df7599e605dd98a02c33980b9786971576b396f806e595f6170295a5e402
  | 8, 6 => 0xd9ce1a0cd96314cbd8a178c2d8a058a1d886ad6cd866e599d85153c2d702bf77d6069045d5a17579d56e1b5dd4a43cbbd4029aa7d3261dd9d2ef3c3dd2cc32a8d0a58c92d0a04b2ccfe6bf07cfa4cb5dcf2bfc21cf0f4546ce88a557cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2caada87dc88e04d1c7d6cdfec7b2b977c78ef939c6961c3bc665ab70c5abd254c57678aac4fea445c401c7bcc3c94e1ec3951c46c35c2706c31a71ffc1c961a3c1a17268c007f3c7bf932072bf604b5fbeaa9bedbe46a967be3cff8dbe28080dbda79e73bd919daabd29a123bc493651bbec2fc5bbe65413bb73ec4ebb314856baf6b536
  | 8, 7 => 0xfb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9305a69f7e6f7f4f7cc7253f6ba45b7f6b1a46cf65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf29d48ebf2806609f16dda4df110d2ecf0ec9208f0cb414af0ca0198f0c94cbff02010b5ef83ac5cef56e089ed4cb68ced407379ed235708ec4d3744ec49cb77ec02065ce9ece1f0e98d012ee955a311e90c618ae857eb01e7b46f4be7919837e6dd75bfe646e807e5ca1755e5b9d19ce5b3348ae4f1973be48b24f7e39c45fae2b31bb3e2699555e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4dd4e61d9dcdb46dbdcae7700db22e5a3dab1a916da3e4308da3bba91
  | 8, 8 => 0xffdc5800ff4ee851ff42f187ff27f417fe2600bafe02d276fdcbb131fdae81a5fd7c02acfc481500
  | 9, 0 => 0xfbb07c3ff98822ded292fa8ecd087d4bcbc2a3a1be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5080000d54008000000000002000000e103001aa6a10000019350800008482440000001041010000005080800000000000080228400000000a10300000030818010c3208000064200400006541220000000000020000000000c008c004400000080a200000008a0818000001840600072286010001914300000000000145500450c02008a12860100029143000d2008a18071099038c03808aa286000043104201
  | 1 => 0x192071000010002880000c620a400004350c200003120b1000009501880000000242060005894200001920310000188354800000c824400000010c101001020510000115028800004281c40000000161010022a011000000003840400092284000005412200000000b08180194404800000b01440000601152000002c0110000118354800008aa2840000000161000001c091000009815480000011284000001812200
  | 2 => 0x2c0710000016018800000712840000651092000019264100000550288000084a1040000154022000001407100000d5048800000101c400000180a20000000090808000201880000640244000025494200003006a9000009504880000ca21a40000324122000022a80100000164008000042824400003540e200002004a10000195038800000b1024000005915200001aa03100000c803880000c6212400002540e200
  | 3 => 0xaa07100000160548000084a00400000180e200002284a10000100048800000b21240000029142000002a0510000002450800004c81c4000046015200001020910000115048800000d2284000005812200003086a90000109028800002aa00400000489420000212011000010003880000c212a400000009410100200031000000a048800004081c400004540e200000040910000016154800004080c4000045406200
  | 4 => 0x860800019441480000072284000025500200001328a100000150388000064a0040000019142000002c6a9000001501880000c802c40000058c82000010a8010000099048800000b12a400004240e2000002c649000010c450800008480c400003540a200001b005100000d5008800002a8244000005885200001900110000184424800004a814400003240a2000012a01100000c900880000c02124000021402200
  | 5 => 0x10d10000000208800000031440000002102000000081100000008288000000250400000019220000000d4100000000108000000304400000002a2000000115100000004a8800000040040000002122000000012100000004288000000154400000022820000000c8100000006a88000000404400000001c2000000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10908070006050403020100
  | 7, 0 => 0x2120151f1a1e1d1c1b181a0e190a181617161514130e1211100f0e0d0c070b0a
  | 7, 1 => 0x3207311630131b2f232e2d292c072b1d2a290f2728201c07272625241c162322
  | 7, 2 => 0xe3f3e3d3c3c3b1c3a16392638161d370f3036351d16070f2e13141c34161633
  | 7, 3 => 0x392549134847462b1645441043420e0f180e411f341f39230f163e400b071822
  | 7, 4 => 0xe5627555436415253410752510f504f4e4d1c1a0e4c0b4b0d160c4a070e4a1d
  | 7, 5 => 0xb2e223e5e3c5e5d365c5b161d0e2e165a1659572e581c160f2957161d55162b
  | 7, 6 => 0x676814670e070e0e661d53391c24660b65141664632b07636213505f6160365f
  | 7, 7 => 0x520b5034710e7070242b536f5c6e5c6d6c165b16166b6a4a070f6a1d16695359
  | 7, 8 => 0x350e3974740e0e7a5b0e1d7a79571d7877140b55167675141654397468737241
  | 7, 9 => 0x630a7f16150f130f5f14160766167e397d0b077c5016630e5e7c0b7b350f145b
  | 7, 10 => 0x1316831d251314822b706a1515815934153967242b1d0e8066170e1625161c0b
  | 7, 11 => 0xe16891c880716070f1b30230a1b7007302387130f0b86161620850e8420255c
  | 7, 12 => 0x18913d1d908f8e3d262b5c351d268d8c3522392b7a1653161f392b8b688a7517
  | 7, 13 => 0xc9e9d169c9b9a3999347c9897071d9639353095941d75740734931007920e7a
  | 7, 14 => 0xb240d
  | 8, 0 => 0xa80ea124a1a7a60e0e1da6a0a11fa51d16a30ea00ea4a3a20e0ea13916a09f17
  | 8, 1 => 0x2e0e1d300ea553ac2ba0aba5aa0e1f0e0e07a20e16a1aa1da4a1a9a7240e39a4
  | 8, 2 => 0xe24ad1fa8b116a00e070eb11daf14a7a81faa071daa0f24b0af1dae1607ada1
  | 8, 3 => 0x1f161624a81d24a3a1a907a9b31d0e0eb2b107a8a3a8adb2a1ad161da8a8180e
  | 8, 4 => 0x161db50e0e1da10e1d160ea41db41d0e1f0e1d24b4b41d160f1f0ea816532b30
  | 8, 5 => 0x1fa107131da10ea414a1a7a5aa1607142eb7a6a0a0a8b6aaa30e130fa6b61db1
  | 8, 6 => 0xa01607071daf0f072b0e16af2ba116a8b807169fa00e2e07070e0e071ca5af1d
  | 8, 7 => 0xb817ab16130ea01db8a91d0a160e0fa81db2a81d07a1adb51d1d1f161db11d1f
  | 8, 8 => 0x16171ca1b7b416a8240e0e0ab7160e240e1ca00e1d1fa1a9532b1d07b339680e
  | 8, 9 => 0x1f0e0e14aa1faf24aa0eaf0e1616b230a824b60f0eb61d2414ac0ea4aa071d16
  | 8, 10 => 0xe181c2b24af1c1d24ac1dac13a81d34180f1d2b530e17071d39a8300a0e070e
  | 8, 11 => 0x71dafa6aa0ab807071d1da0070e1f1d301d0e1f1f160eaf0f0fa0b4af1faf07
  | 8, 12 => 0x39240e1d163924240ea11d18aeb724a1a20e0e16a01f16a29f171d07a0079f0f
  | 8, 13 => 0x16b01617aaaeaab0ae0e39aa24b2300e2e1dab1d1f0e07ab2416af161dafa524
  | 8, 14 => 0xb3a8a1b307a71f0bac13aaa0181f0f241d07a81caf07a807070e2e1314aaa00f
  | 8, 15 => 0x53240e0e07a8aa071f071d2e0ea1161f0eaf0ea8ab160e1d0eafa8a1531c0ea1
  | 8, 16 => 0xb50e071d0eb00e14b50a
  | 9, 0 => 0xe0e160e1616161d0e16161616161d16161616161d0e160e1d1d1616
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 365 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 365 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 366 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 366 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282346398988265030501122728056061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102372__k11_aux

theorem PEqualNP.Outside.V_meta_102372__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346398988265030501122728056061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346398988265030501122728056061952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102372__k11_aux.upper, PEqualNP.Outside.V_meta_102372__k11_aux.lower⟩
