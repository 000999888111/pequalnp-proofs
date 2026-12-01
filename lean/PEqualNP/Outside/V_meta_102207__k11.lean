import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102207__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa0000000000f000000000000000ffffaa0000000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000c0c0c000f000000000000000ffffc000c0c0c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00c0c0c000f000000000000000ffffea00c0c0c000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (29, 61), (41, 105), (44, 60), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (73, 105), (77, 109), (80, 112), (81, 113), (84, 116), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (96, 112), (97, 105), (97, 113), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [28, 29, 41, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 73, 77, 80, 81, 84, 85, 88, 89, 92, 93, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [60, 61, 105, 60, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 105, 109, 112, 113, 116, 117, 120, 121, 124, 125, 112, 105, 113, 116, 109, 117, 105, 120, 109, 124]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [111279069543536, 58469091209276, 111244841087081]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc00fffc003fcffc3f03c3f03fce3320f3b0daabccb6fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffab7fcffdbf4bc3f53fce3325f3b5daabccb6fffffaae4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(14, 78), (22, 86), (28, 60), (30, 62), (30, 94), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (70, 78), (70, 86), (74, 78), (76, 78), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 22, 28, 30, 30, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 70, 70, 74, 76, 80, 82, 82, 84, 84, 88, 90, 90, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 86, 60, 62, 94, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 78, 86, 78, 78, 112, 86, 114, 86, 116, 120, 94, 122, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [99188483177584, 63902038519868]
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
  | 0, 0 => 0xffc000fff8000ffc3ff1ef83e0cf03f71cc62c3cff368c67ccb6ffffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeb50fffb2b7ffcbff7efa3e0df53f75cd6bd7cff769cefccb6ffffffeab93
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (22, 86), (23, 87), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (41, 105), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (70, 78), (70, 86), (71, 79), (71, 87), (73, 105), (74, 78), (75, 79), (75, 107), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (88, 120), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 22, 23, 28, 29, 30, 30, 31, 31, 41, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 70, 70, 71, 71, 73, 74, 75, 75, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 88, 89, 90, 90, 91, 91, 92, 92, 93, 93, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 86, 87, 60, 61, 62, 94, 63, 95, 105, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 78, 86, 79, 87, 105, 78, 79, 107, 78, 79, 109, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 120, 121, 94, 122, 95, 123, 94, 124, 95, 125, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [60676736699964, 100309486943344, 113650946699350, 113504027439209, 63902055360828, 116682373282894, 113383768479310, 112382906820976, 100257946811497, 116802431040624, 63073128959548, 113486716288112, 119002442395708, 112279961825614, 100292775145558, 60607815381052, 57570265878384, 59572931881276, 113383635303510, 100309486419049, 113650946686038, 113642324971094, 113642323210326, 113383835463766, 113641533501526, 113383835463758, 57570265747056, 113650126385238, 60608016707644, 65005862416444, 109105849908336, 91496214576240, 58674072409712]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 6
  | 5 => 90
  | 6 => 701
  | 7 => 2657
  | 8 => 1369
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf71dab5d82456efd551bfe141f53026d1a7b450518fcdf20
  | 5, 0 => 0xbf0b75faba7d8018b9ac7184b77b4700b2f4406fb1661f8eb10d4d7aac7e20c7aa8681bda6070a1ca50835e0a3e3d8b1a2e796b9a2e1c58da15462cd9f129d609b00800a99c0181a8fd4d6328cf00a668b504ccb8945989f893557607fee0c497a1488887828d534764d98ca6f11163b6b8fbbae6a33f6e66943957168f3e051689e4b7565922a46637f89d062baee5f5a5dd10f59e3789358e7369b5113cb544b58acff4a2a509e4947dce947c4bd9d4576c9cf399b69353985404738b77acd32952fd32ef1b7af2ead51d32e01f73d2ce94c362abca27b1ffd08c21b758e4f1b73f66a17887c7617029d56135e57fb0e68e2060c4bb1370877001e07136b36
  | 5, 1 => 0xff55bb98f6e03094f67e80e5eb1db476e9973b3ce500e028e44bdcb3e21b1687e11bdc67dfff4d0cdefe6006dd7ffa21dd3c8040dc28c2c2d9061adad86d9b81d69b048dd6023281d2b4151cd20b8f82c5b8a4cbc3a438b5c3a0bc59c243bbe1c1f9919fbf22cea2
  | 6, 0 => 0x1605267d15f1f44e15ae576d14f2e7dd14952d9b14820ea51480d75c13fd840713e2212913863b64137581df135d12e3133958aa131ee0071291398d11f49c3411cc76e71152e2bb10eee76710da272c104ff60410459ded104281040fc615a70fa9a8ee0e1fb5930dfdc9e40db84e1c0d82f9cd0d1f53250cf95e9b0c7348560c47d89e0b81095d0b57f8c80ac95fb70a5733370a380ef109e0893409932c00095f087e09448938090b099508bd1d90086ef3300783f89c0750ceff062a8c4005bbe441047c4d100453b61d03eb20ac035107b002941f4d0252e203023c92c602340da3020acc9701c6b5520186902f01657f35013de6df00a68ee700230636
  | 6, 1 => 0x2df5f8062dcb98f82da4a7862d461aa62c9b5c252c81572b2c14dabd2c0753bf2bc5d5e62bb455822b52e68d2b4452322a79049729f756aa29c851fd29c32ffb291c92c7287314ea2868bc6c28351231281ed4c3277a1cc4273b1348271cb5c72717319826c248cd2678fe5e25f9d85725a0957925103f7b24f8a97223f00b6123be073f234c6368230de6e321e4e0ab21b7d722219ff2dd21945af421346b2520c37624200fcb5a1fdbbd031f655a1f1f1dea851ea9ec001db701da1db26d451d4a3d991c8bfb3f1c465ea61c106c0a1bf8658f1b45469c1afaa60719d7d27919b145fe18fe1a4818aa20c1184ab14017f6bf5a175fd78d170e011016dc6ffc
  | 6, 2 => 0x43ebabbc4317e327413d3c97411f5d9740bcfef840a38dfa40a0566c3fc4d69e3f8ded173f65e7f43e7d06283e18fce23dd9ec3d3dc53ec43d59a9933d0300a23ce114f33cc250a83c14537a3c06c8543a7f17023a39cd8139fe346c39f0d07a3929f31738bf8e05386e5ce637e1ea7f37ccc28937b2460c379c6eb7378053da377a83083701c371368cab0d367d8b8736593525361a8472353c1963351a2db43500a9b234e409ad34e3dcaf3485aa1234431617342c811f34024ad933a48887334cebe1334a799e33354f04330b397132de056a32cd53bd322e71ef31accc2f314f3ef7314192cb30d6b87e307309c33046035d2fcbabee2e3ce75c2dfdee47
  | 6, 3 => 0x5b458e435aff29b35a7f16b65a7e06c25a42e1225a0d639959ec4f4759cf68d059c9e3a959a8d69d59a5c11f594311d45912eafc591270ca58e7369b58af886357c9586b55f7757a5544598e552a5ef654c2e86d5473df6053de97fc53b5d43d5336c19653326074524bda1851fecc1651cc636e511f33e3508c0160504f97585048068b4fb7de504f4c5eeb4f4b97374f2fe88a4ed6a9a84e7cffe54e21f1b74d0331b24c9785b74c65d1834c0dfd034bfb95894b8413784abb23554a722e714a219f004a057c2f49b2c923491a439a49048f0148c8cb1148b85656489c325f487fd16d462dc0594606c09b459011d14441ba77442f1a90441ee50344169499
  | 6, 4 => 0x7468bc157396e9be7381c1c87377ccf0732f82477293de88728d3149728cd00e72571e787219a2d6720a766e70d9a74970cf2cf3703bf0c27013aba37009635a6ff683156f6ce1206f099cbe6e95811f6dbfce0d6d76b1276d6b677e6cfcd7956c99978d6ace7dd16a102b7869a36d2a6986089d693f071d68e1cc7568c0ccc06856d0b9680a6c7467bd7f8a67bc39d96734e3fc661f824865eeb88d65296ace64e6d5ba64cb72166425a81963ea1170637507aa62ed0c36625d20d16247247661f27892613e277260cce5f660b668d45ff6521a5faef2ff5f50c1475f338e545f20eae75e4dbcaf5e0cd01e5e0673935dda439a5cc451b75c5407bc5bbe0abb
  | 6, 5 => 0x8befd71f8bd1ffd18b9166628b72df238b3372418aa32a458a7cfb0289f7d1be8956d8cc890e09fe88c4b2de8823d75a8756b368873be07d8717270886b4123186b3ee7f86a2239d85b60a3884c738cd84999dec845d9c6c83f8df6483a5e9a382cc7d1d8246d52882015d0e819f7753817bd17a812efffb80f3d90c80ae08d9803246517f54d1e87ea27e177e6629c17d5803057cfdffb67cfb40037ce0433d7cd0a2357c7b654d7c5316f07c4178027c27438e7bea158a7aa696437a7fede97a33b7f37a11cc44793f8f917922e6d87906935b789afcba78961432784c4c497845aabd77bcee9b77ac8df57760554a75bc646c75548ad075349c2974d4c0c1
  | 6, 6 => 0xa2b3650ba27b76baa1bdea7ca171b1d1a13f706ca10f204ba106065ca0abddc3a09329579f430d359f06af359d84e3ab9d7b12599d5bed8b9d3a01dc9c67beb79b468ff39ad5ea269a58c5f79a0784c1997be8d699259f9c991f833098f65cbd98c57d1398ae475197ef140e97e161999700e681969c12c395f7e16b95bbaa9495932e60955448fb9497dd3494317fce94193d6893f2853093b109d493719ac69364265a932ca9f092f328fc91cf9a30910c389590df5e359099eace9077ff1f8fd583a48f4d7a8f8f047d888f025e688efd1abf8df247078de81edf8dd0b7ad8d0997eb8cf978fa8cdb9e198cd22a018cb247738c98cfbe8c289b3f8c03d519
  | 6, 7 => 0xbc577e96bb9ec7a7bb40ceb2bb1c93a7badc8891bad05afcba7d9b82b9fbcf51b96108cfb946b902b9297969b83ef91db7dc42cdb6e9522bb5c6cb83b54d66bab46417d7b430dc2ab3c64f44b398076bb37294efb36cc8c7b31a9de2b2255057b1c02771b186ab5fb12e33d6b0b561a9b0704765ae9bd81fae585587ae2cfa87adf4fb33aca7f892ac5a2291ac51d227ac20446eab7ed8a2ab053593aafb15e4aa77a414aa1e1788a9f3d39ba9d352cba8f2450aa806d3b1a7926221a7820168a7758228a72cd026a693e75ba65f85e8a5c99a1da5a0bd5aa58fd4dfa5634d9aa5627e44a53b07dca52699f1a482680da39652c7a3536ec5a2e796b9a2c7f492
  | 6, 8 => 0xd690940ed674c702d63167d1d5ddbf54d59aa622d5820687d50c726bd4c3268dd44a7643d3d4551bd344d9d0d3144097d2ebfd07d26ab654d245fe88d23e51bbd23d34a7d1fe8ff3d1eb2a93d12d4ba0cf71a7dfcf1baa75cd7e540fccccdd3bccc02013cc2cfe5ecbc1d730cb78c11acab14746ca2017aec9f52c19c9ce824dc9439cb4c8d88206c8ba167ac7ec58a8c6e7d77ec62a5cc8c4b985c3c463debec43b4dd6c405e489c3d8d699c3a55e9cc2dbc266c2b52095c2ad72aec289b0abc27e78b9c26950a0c259306fc18e893ec14b14a2c11ed75ac0c8ff99c058d8c1c01d4c69c001035dbf778c79be78d736be57dd98bdf57983bcc1cb95bc78b6a1
  | 6, 9 => 0xe866a55de866021ce86049dbe85cf7d1e85caba3e83b0c22e806d60ae7ed00f9e7c2af07e7ac0757e74f12ace704dad0e6ff76aee68a1328e63e1187e630eb4ce62a4ff5e5fc3eaae5d08470e582e842e55accb7e51ba887e508611de426bdc4e3c38a0ee392bed3e391b806e3094c3de2d2ef2be2aae3c7e29fc211e27839b0e1f29978e196985be17f090be14d36a8e1376e0ce11c4e58e106d764e0f10788e0e58dd4e0a8f6e9e04287acdffc6899df68e9fddf4548b4dee1cfa0deca5c6dde2c2ce8de15e203dd9fd9aadd14f813dcd55dc3dcce9c50dbcbd794daeb2d0cdac790c0d9c0cd35d8ef011bd88e0cb0d7e25bdbd76038f9d7478246d72da9c9
  | 6, 10 => 0xfff89809ffe8c203ffe8bc53ffb3482eff20719bfed3f6a6feb0d464fd2d8d62fc67feddfc4fae42fb8a5074fb305bf4faec67d9facd380efa8ebc6cfa75ab87f9f19046f9cca946f9871a24f94cd436f9259fe7f9009b8bf8ff325df744a425f7313fc6f6b22716f5d78a13f560cce8f4edeba8f490ecd5f48ff787f3f7fb52f3ebba22f3e6424bf3c7877bf39412edf35cf643f3539d92f28e4b8ef185ecf7efcd2563ef069d33ee7838ffee721ffaee6b1b96ee3e668fed897f37ed734f7ced679388ed11249aecf4126dec45317dec41a986eb7e54aeeb0d498eeafbfc99eaec39f0eace9d9feaac4334ea8212b6e86fde28
  | 7, 0 => 0x72b8fbc06eb86ba06eb5efe06ea8bbd06e6a5af06e68293069f90bd06931115067fba650679547206702c4b065e0f150630f1ee061fa53005f4b6be05d95f5205a2884c059368410587632c056c0a58054191a1052519cc05097b7404c274a204b784ae04999e05048b09aa044817e30409a9b203d1490503ac647f03688d65032be6350307533203037fac02e3c52702d6b59702b5072002af43b602a5da0702941f4d02884e5102364a08022d51b701fe7fba01dfc60501db182601d9bbc601c8edaf01c0a2e7016e37730162624001520e1400fcbcf600e3454100d8554d00ca600300c98b4100bd3370009aa86a0090104f002734cd002483ea0016ae53
  | 7, 1 => 0xc902a490c8af2c10c5d80320c51f0e90c3989910c18f2de0bffd62a0be626c50bda75390bc14fd20b691bf30b54e87e0b5267ab0b4e86960b4507a70b4428630b39e2650b37ca880b35b8ad0af91c830aef37990aec1de60a91bd830a6e173a0a61ec200a5779500a54bc5a0a4627ff0a448bfe0a3ba75e0a35e04f0a3338700a16031a0a03363809e8b8d709c3526309928d3a0990f8f60975d7d209380fd4092e377c08ff05a508f199e808d2564308bd1d9008aec66908a75b8a089a90f10898c72f0891d3ec08809e490877477e084aa35d0827c1c5080ed28007c812d807b3f6a507b03a6b07986884076ca8b50769d0c807682a9a0752c675072f7f9a
  | 7, 2 => 0x12e3be4f12e1a7ed129de70a1285c3ea126d9114124bebdf124b489e12373fbc12244500120d0f3e11bef23911baf47f11a7f5891198a3781184775f110d860010daede310cb24df10c2f5051092fa65109118041090d49310820ec2106f59aa105fae6e105286ac1050cf8710215d4f1019c3b4101631ce0ffd77280fd04d310fbec3860facef040f7709dd0f682ec40f51ff090f4dab8f0f3ec5f50f1bbb400f00ef090efe9d130ed8e5b90eb4685e0e9bbe830e9ae28d0e7231730e6fa2b50e150fb00ddfc2d80da8d0900d8014360d7f896c0d69f8b30d3d499b0d302e450cebf57e0cde70a10cdaac260cd661dd0cd062b30ccacdd60cb169890ca67d53
  | 7, 3 => 0x19011df918ee90b718d47d7e18c41f8318c2ec0818a1d522188ddd57187aa23a1874ded01823ad111815c0da17e67a6017d0b1b817bf34b4179f56e0178e88c9175808f017115e6916e5b9d016672ff0166030cc165ad6cc1651f184163e723d163d2d17162a77ff1626f008161fbdca160187df15e7beba15e1007b15c9631715bcb092157da31b157a29341557faf4153bfe36152e337514fe3c5e14e9bf2214e04d8314d3854214c20e4a14bc4ede14b6dbab14a557e014a27132149189b6146ac20b14675938144ed47e14339b25142c76a4141e639313f1825713db80c413cca60e13a8855013a74aa01385109f137d159a13525e14133b4337131ee007
  | 7, 4 => 0x1df8bd821df847301df416091df2033f1de9b2d51de50b0d1dc68fde1db8251c1d8e46ca1d79596f1d63285b1d3c2d0e1cf51ab41cd9d5571cd38c101cbc460c1cb72b1e1caf01861cadccc41c71e4881c5e9a9f1c545b141c355ec21c1b4f211c0f84c21bf5e1041be5404a1bd03fd31bbca6341bb5f8361bb123a61baa94c31b9163dd1b7c88eb1b7a376a1b6db82a1b5175891b5065e51b072cbb1ae187861adde1ea1ad7126d1ad303bf1abab8251aa030a61a8af6b41a7d1fc81a7a907b1a64ce491a609bfb1a3b5f241a1c587a1a05dbac19f6988819ad79f719a37236199b8946198d37cb19832d15193520121931313f192332671919e216190d62d6
  | 7, 5 => 0x2372d72e233d998e231f235d231151c222ee679722d4f88022cbbd5722c9928a22bed46022853e74227764612272eecd22508b89222d056d22253089220960de21dde09f21b8a3e121b89a8621833ea1214d43582116864820fa014820ec95f420e0c95520d44a1520cf6a4720c57e8d20b904b820b16fa020ae55402095c482208e2214208cfc252086e9f0207154e2206c5824205b4efb20525893204a2fe5204a0829203d16de20187a702014f6c6200418632003596b1ff868091ff036351fe02fab1fc4db351f714bb31f47c6a71f3c79491ef8e0651ec773911ebb6f221e99ebb21e8773b91e6fda161e54eed61e502afe1e4bb9171e17dfef1e164d8a
  | 7, 6 => 0x28b48a2f28a985ec2899f5ac287c78b02879f2b528727a4428681886285c4dd9284d8d95284b5f04283e12892831dca62829122c27e6f2c827daf61927d81af027bd0b26278bc274278b7ca527848d532773b8db277030e4274327e3270442b326bde4b62690bff9268b5817267881be26668a4326653d7e265d7657263cde682634f4c4263428a32604191425fbf88525ea264325d99be225d0e70c25c8bcd825b8ea7e259602d1257f0c5b25615580255e7f55254d36b0252fb73d252e773f251ff9a024d1ae5b24b201962490f636247402ee246cacb82457c97324547e98241e76af241b425323f4142323daaaca239e1706238c1e282378220f237472d1
  | 7, 7 => 0x2e0e63d32dfeff862df7d7e62dd1e7c02dcef4e22d964cd22d8fa4172d7813492d46e0c92d36a8552d25b5b72cc663a72c9b5c252c8ff57a2c8ec7e42c5edd722c46766c2c1954252bf013192bc41b672bbf38c12bba257a2bb31bf82bb16ccb2ba9d5592b92157d2b895bc02b7649282b6bd6b12b6264c42b57f9062b57d14a2b41ce8e2b2ee6b12b03cfe62ae907422adb17f52ada22932ad6f7972a9d14172a90604b2a5c92ff2a5397032a23f4e02a23497e2a11410629ffda8d29ecf39b29e3487529e0b7ed29ce02d529c542c329bbf25329b8cb43296ceded29689b072931c02929118cb728fb3b4428f77bf628e7344628c575b728bee00528b5cf0b
  | 7, 8 => 0x33d34bc133aaa62733a2557d338d7ef4335a973e3352c39633444f003331924833153461330b397132f050173293c93d328181fc327dfa05325fc724322ea59131fa49f931e848ac31d1f65631cb1f3231c0736031b1172131af5226318250eb3124f00d30fc9c9530f8a76830ed730b30ea050630e893b330c1874830c0c03f30be633530b8cf8c3096061d3070eca3306c4876305d900f300a61342ffe65202fbed9f72fa98a592fa77c282fa1bc442fa12ac32f996bda2f96fda92f8b44352f89be502f8054412f60310a2f4f3ae72f3605002f2ce4cc2edc79862ea2529b2e8eee022e7a9d432e44bd4a2e2d98992e2af0ab2e1b1a982e17c79a2e10974f
  | 7, 9 => 0x3b3596cf3af7f12a3a6dfa2b3a39cd813a15bdcf3a12801f39f0b0df39d7a5d139cae2fd39a231d3399b3f9c3994500d398eef70398866643966a7d53960c47f395d73d23927368d3904278738fac1bc38dddf4338b4604b389862be386169bc380135dd37e546ce37e3d60a377e35a0377d400337235dc336c96b7d36c2c61036ae235836a54b32368252be367e9fd2365c1b033652973f364a8554361b784d35d8f16f35d77e8e35d2ac5935bd43ca35bd0c7535a094a8357a787a35758123352a87163524f82635182b3f35001e8d34fd8f9434f621a834f5a8ff34ee810e34dbcbf634b1ebf2347febe2347ab70e343c79b93435bb9834001f3133fed9d1
  | 7, 10 => 0x40cb0ceb40b38b23407c8821407773e1406732c94062af31404f3bbe3ffd49f73fea01423fdcd75d3fd7371e3fcdf0de3fbea8f13fb322fb3f95bfc43f939def3f7e665d3f61959f3f4384b93f3f760b3f0ca2f23f02dc7e3f0028873ed82e5f3e7ea2cb3e7a741d3e4b1ee13e18fce23e1330cf3e02b9c43df1af803de04a3d3dcb5fbb3db5a0413da1925e3d6d90453d6446dd3d57ec1e3d46296d3d3953f53d2edc593d1524cf3d0b30453d0300a23ce114f33cd70c963cd1237f3cb5178d3ca515ab3c87c1cc3c766e513c763adf3c7613233c1464d73c04213f3bdd40a63bb7bdcc3b93f4723b8dcaae3b7d12d03b6bad703b56b80b3b4a39333b38293d
  | 7, 11 => 0x48471d16483e998a47dec64c47c2e0ae47bfe513478b049c4776b23b47555d4e472c79c2472b46ac46a7880d46401453463687bd46250cd2461ee80045f5b28c45cebaee4598f8e745791cda45553f88454df6fc45436948452b12f5452a8d1e44b9d7f244b4b4444482dbe7446036eb44589164443990f343eeb5a243ed5e4243d6326943c39038439b68924361a93f43544937434e2aa44345535f432d4a3a4313e07742e5da0542d043244299814b428ebcaa428bfec1426a4032424d1e514246cc51422a4e4241dca50e41d1236f41c2214a41c1df4a41ba6c90417fc0944173eeaf416478b3415977994128b8584109846a40fe280f40f3479240f24ed1
  | 7, 12 => 0x4db7fa7f4daf738d4da34dc14d9065bf4d5727714d39769e4d00fea84ce3b64c4cdeec904cafc42b4c83a5fa4c7b214e4c3be6884c30b8a94c0fbdc54bf834c04bef3d264be803844bd606374bc22b444bb054c54ba1df884b9d19a84b81d44b4b7e2cae4b5bdbda4b55cbb84b4903c74b49022a4b0b215c4b032b994afb42544af7ca634ad8304c4ac5b9a74ab3b23d4aa167104a9105ab4a77870c4a4e73654a476bf94a0ee0714a011a0449fd5f1949f3b1cf49dd75b749d394c249c3ddf9499967a84991c11b498c6bec4982a83a497468f2496f69e7495f0b0c495d7fa1494aa0a1490f5ab548eba98648d1af4748addaa048a0f85a485b9b8f485aadf0
  | 7, 13 => 0x54f92f2554efd2e654c5c3a154ac180854ab2a7e54819ad65476faa35462dc165442c475543192965410e65d54101a5e54096d6653fe502253e2c52953de97fc53da855c53d69f4a53be1ef953b74a9a53a9b55e536a91e2533f520a533ce560532dee845302960f52e70f8f52b0354c529eb8125263dbb4525c0700521abe4551f84f4f51d60f3151cc636e51bd311251bceae651aa5b7b519b33e6516870d5515f63465025c54b50216f3b500991ba4fdeef984fdc9dd44fd735c54f9b58fd4f95f2914f902fbe4f475a144f3dc68f4f3155844f2645464f2366ae4eec50ff4eddeff44ed921a54ec9c2a14e0cadc64e04f6154e04851c4dec75334deb8f02
  | 7, 14 => 0x5b2f385c5af9d14a5a9e3d925a9269665a82492a5a659f515a3f1ea55a25d2055a1e2c7e5a1bbdbb59fde2ca59e968a859e6eac659c7dc1a59b96e7759a76ea15991bd9f5991b0c8597b1e44595a8fb5593432a1593190ac5913de8958fc3f3e58952d38586b5a9a585f81d55821f3d6581dde9757efe95c57bbc01057b36da45795859a578f333a57896fd0577cac46576d74ab571ac8f057105f8756cf2e8f56b5b48c56b5173b56b3e7e056b3893556a319c95682f50d5672e87f56706fb2566cd1dc563d0efb55e8acb955e5f96d55e3890655d28c7355999c045596417f5584b2875565e3aa55627936555b6abc5547e0d55510b39e54ff352254ff0d66
  | 7, 15 => 0x608021b660674cdf603d677f6039df88602730d060171ebd601628c45fe8db155fd6dc105fd6473d5fb94ce95fa49b895f57bf115f4ccf1d5f24a6265f01698f5ef28c9d5eec8e9d5ee5f0345ee1b02f5ec9c80b5ec9502f5ec75b615ea479365e84028c5e7eeda35e7a70745e21f32a5e1180a65e0501665dfd2e695dde03f45ddd122b5dd98a345dd4e3c05dca229c5da43b845d81b6995d4a518f5d448e255cf5910d5cc3198c5cb7b4485c8581a55c79e6b45c7829765c6f06355c64ed535c5e381e5c4ac3c15c4483305c4423e25c2887bf5c13b8715c09abb45c071ca95bee89055beaa7ec5bd7019d5bc1c96e5bc0aead5bbae5095b9340275b5bdba7
  | 7, 16 => 0x67886c8367828600675ff004673ef015670e1cb866e9484066e2dce066991e536689ded7665459e066411bde6602d4796602c52a66028f3c65f834e665e1950165a550f965a3f96a65a07173656adec9655ca04e654de6516526cf0a64e7d4c564e4a61b64db244e64bc79c5647e4f74646eaf97645d12ab641f140363f6989a63e7f16763d7187c63d616fc63ccf71a63ad1c90637cb3906370652b630f3999630a18df62e9a1cf62e1516562d1bbfe62afc3ac629bae8562601407624cbc896236c44d62369c9161c56d4a61c4ca0961b8fef361b2090b61a383066181971b617bcd02612176f4610723526105ed1760f3955360b4ef9f60ad96c660989c82
  | 7, 17 => 0x6dff6f096def1a866de78ef06dd475796dc9ac696d6340dd6d5cf94d6d3548756d294f9c6d1b0e596cfe579d6cf31dd56cf2dada6cf2899a6ce793366caaddd26c99d2e26c89386a6c8448876c543ca86c38bf4e6c269d1a6c0ef7276be7b7a56bc734426ba53ddb6b956cd36b91a0936b9178b06b7f01cc6b68de716b606f4e6b56f87a6b3c4b4b6b34f9f16b2975c86b12ba756b04a4196af397156ac05b686a9942516a7750716a5e80fa6a5d6d8d6a1c89146a09992e69fa57be69f72db069d17f0b6983ba13695d18486937a9b768e1cc7568c9207468c8312968ba7f1368a0dc1b68631a7e6810f87c6810395f67fe436467ba188f679e9220679d2e7c
  | 7, 18 => 0x7516bf6674ffc07c74fe44c97477b381746f70fc7415c86473fad5ba73ed845973e0f25573b93c3b73a2ad457397b729737a66e673728860732c3d9a731e70dd731dec5973199b927318b350730835df72fb49e772f059f372df4f9f72bf372772b66a127265fc2772562a0c722e46e572226be5721be5d971f0a60171ee1d6671ca9ab8719899b971809d01713c407e711e87ac70ff8aad70f0696570e818fb70b89b57709b34bc70988420709007b3708c04e0705baf72705a60a2705096567047e444703d20ac7029b86d7001187e7000a1446feafa706fe36aab6f7558536f0d31046ee49ddb6ed9ebf36e93a4626e86f26e6e6c0d696e295eb96e10a14a
  | 7, 19 => 0x7ba893367b92d5907b8b765a7b87862a7b6994847b4e4f277b4e07a07b2cdee67b286e4b7b22aca07b2246947b205a2c7b0f8c157af6e92c7ae5581c7abdbb327aa2ea437a9af9cf7a90138879f31e1879bc33b479b41a4379a807f879478440792b56327915f6877907e91678fac20b78ecf86978ba07ce78af36c17897571878961432788830f178804a33787a557c786ac26e785501427843119677f5cd547791050e77848f7c776d562d775bb9297753c4ef774daf857713c9a176f2570576abe47e768628ac7664c19b76547652762e75cc762ce7f97603029975b65fd375ae762f759330d275904a58757ec6317570a5497567283f7542fefd751f57d8
  | 7, 20 => 0x8168d1ec815d7e598159c9f08141899c8139b63e812d36fe81123de180b062338094519480761e00806c4422802d20f980295af18025e3c080174aec7ff7c77e7fefb15a7f7740317f6653577f6643967f615d1b7f480f877f1aac2e7f172dab7f0d5c5f7f03fa247ef0b9af7eeebb767ebd748f7ea82eef7e92f75d7e8f65687e8830077e86ee8c7e738c597e36f1407e0913087e01dd267dfe23147dd165517dcb65a27dc3de7e7dbea5f77dadb6747d9d1b4f7d87add67d7f39fa7d78da657d573e807d4e079d7d475ee27d2177ed7d033f977d0107c77cfc958b7cd4ce537caee35a7c8e66227c674eb07c54b4727c4de4f57bf5e21c7be6b32d7bd4fcb5
  | 7, 21 => 0x86d4761386d2dcde86a6bff68698f625868e9052868b433b868ac88b86815118864f6fe98645f2558624ab3a8612a8a98611d767860986fd85d7f94485caad4c85c8c0fd85ab29b3857a9b8085666c83854b18bd85325e8685264d1984c8866884b54a5f84a63bd98494ef128490abad848f9194847892e484634d4484554d61844e15b2842f58ea842ce847841b1ca4840328a083d5cc5e83d55b4e83c1538f83bdb7d783b3d10983a36f5383a1def08395fa12836a57f883631c4283420aeb83089a6582f8317e82eac36982c7909582c43cda82af60f1828639148269d1828266625e82649a208251b45282483f678246d52882184463819f7753817ed132
  | 7, 22 => 0x8d44168d8d391bff8d32f1478d31ab898d2739828d0962348cdd274a8cd964bb8c8f94688c4661908c1de0528c0c10e38be421fe8bdc157f8bd1ffd18bcc62508bb7d2648b34b7658b3372418b313f378b0637128b05909f8af201d28adf24788ac96ee18ab1aaa88aa6c8a88a89fb078a55d2268a11c34589fc154189f3052f89da4aa789b5f81089a68d6f89943981898c180c8973e9a4896d434e8959ec9e890870db88eb1ddf88dc4f8288db1f0e88d88a2d88cdd0f988ae477488a5e1be889e29b888856b3a885e78c2884a06e788100a5d880cee8687ef607b87e6404787e4af5d87c77d8587bd0df2875cc5a7875bae168746381b8739ef8786e9adc2
  | 7, 23 => 0x928f37499254013c92228e6392165aca9205fc0f91efb2f691d5fadc91d10b0191b217d391a1805b919a97cf91945fd9918535209181ceca91519451914b90ad9148ac6d913fc5b2913362cd911b07129117501e9113a2ba9112ac209110daea90fc68cc90faa97290f27a0090e847ba90e37b6190ab7929906cc8fd90274c789021a2cd901e67d39004c8ca8ff1716e8fcb74758f9568fc8f7116658f4736618f3d7c9e8f212ce38f156fc48f0d1f5a8ef1d9fd8edb91a18ec5d16a8ebddac68e78471a8e51afca8e1bccad8df3f5888deb1aab8de891008de81edf8dde53a18dc931fe8db6e1138db264878da15e9c8d9a8b918d8cb23a8d5a4e2c8d4c72af
  | 7, 24 => 0x99f2fabf99d39a8b99a96ef69997dd09999572f6993a63059932bd7e992c23bd9926d7039907b8ee98f0df7498e9397c98d5e95c98c4880898ae475198a64574989434b79886f9ef983a80e4981c1dba97f1a08897ed280797ec0a0897e1972497b63d41979656a297457b0a972ba9739708ce5c97047a5c96ec295d96db3fa796b54cb9969f2afe96952d7696908a20965f42d896306b7795c3dd109575994b95738f3a95607155955aa24e95567c7d9555e7ed950e31d494b4569094a40e89947d2523944ae957941a97b693e5cbe993da54a193c53f13939971f6938aa135937bc7e493646bf09305119f92f328fc92cbdb9a92c712f792b856d692addc80
  | 7, 25 => 0xa024f5469fe9ec669fac8b849f80774c9f73db939f6208409f473ef19f4083149f3403d49f2dd7079f19e2ab9ef5815a9ef1b5419eeddbd39ecddde99ea443139e7c33f89e6b8d929e5a14da9e57715f9e5494c79e522e459e4b06549e3937269e1e2fe69dede79d9dbfc3e49d94ea5e9d67084a9d65f69e9d59fc909d4c36309d2587949d1ccf2c9d1992669d1829b39d0b531e9cc42ee09ca0039b9c76cb349c6c5b109c542b6c9c1267809c115c8e9befbcf09bab27c59b69b2ca9b680f909b0f5f309b0d9c679b0cbe509aff38ec9ae143e99add7a5d9a9a9c9d9a74c3bf9a71029c9a5d01ff9a552cae9a53094c9a3e72399a1ae87b9a1675e099ffa31e
  | 7, 26 => 0xa76d6ab2a76b286fa75735b5a7506f60a73cfccca736751fa6e34638a6d67604a6b712faa6a8f0bfa69dcc48a699e0a7a6971700a67bea5ba646a3d4a626a7f1a5fb676fa5fac5e0a5f5ae79a5f12649a5ecd2b1a5eb437ea5b70c88a541e7aea53e5d47a5131d6fa500c3e0a4d55030a4cde5cda488fc3ea454e127a418a43da3ff56f5a3f4557ba3c6529da37e26e0a314a13ba3120dc9a2ff69a9a2feb719a2e7a993a2d4b0bba2d128c4a23591f7a21b967fa20951b7a1fcb7b2a1dd5d1fa1bba7cca17cfcbda17419bfa14e09a6a144e972a13bc272a1340ca8a12ecd69a0ba5741a08cbf2ca0801229a07a6f98a0761805a067d86ea03607f4a0331f3e
  | 7, 27 => 0xaec5fbf8aec08c48aeb1f0d4aeac7f4faea20834ae996afaae536968ae46bcf3ae322b3fae320383adf88a58ade9067cadc0bf04ad97e07ead87244fad49e388ad222919ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac51d227ac2c6002ac2a84c5abf60691abef5dd6abe0428aabd1ae2fabc4f88bab8d39dcab88b128ab6fb49cab4a57d0ab40e85fab392a54ab2b35feab1e6490aafa63baaaf7b587aacff15eaac1d3c5aaab4b85aa5056b2aa1d5a1ca9b78b09a991ef4fa978411ba964a337a92d2baba92d13a9a91a900aa8dc3fafa8d35f4ba8984b13a894feb5a8929e0ca884c648a881cff4a84b7043a7dcc229a77c3381
  | 7, 28 => 0xb5504a53b54488cab529253cb5179399b50cda0bb4b86120b4acccbbb48a66c7b45d2689b4098ec8b399a7ccb35d4953b34f9867b34e3acdb3467aafb2df2d80b2de4f3db2d0ee38b2be0dc2b2b73e45b2789a5bb25f9167b24ac5edb2173e28b2115aa0b21132e4b1e014ccb1d6f7a8b1c24a7fb1aaa775b17c3b22b17be717b16f8f89b1575fe5b151df95b13403f7b12b8a76b12126ffb11e3baab11cd10cb0b93c27b0adb362b0909555b08b28f8b07fffe4b06b73f1b0632387b05be5f4b03607c1b0121dedb010d0e0b0040d53afdf39f1afbf71ebafbc9eafafb0dd90afa095e0af7c2f46af6debc9af586127af30a67baf1e1cf4aef18a41aec6dd05
  | 7, 29 => 0xbc2fee86bbec2d10bbd9aa7dbbd46856bbc864ccbbc3745abbc060fabba811cdbba7e2a8bba4b099bb70eca8bb700a64bb5a9863bb3418a8bb30dd3ebafc974ebade98cdbace1b3bbabe8c3aba7fb0abba7e2584b9d3c315b9be1247b98847d3b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8d0c4b4b89c9b0fb89a4bd5b888e3f1b86bdc5eb84bc6d0b846c6edb8160f6db8154242b80c81d9b801eb92b7c8b347b7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb754e947b739b4d9b732f888b727f27fb725aa10b710088cb6b87180b6b77083b6a0808bb678c9cab6783b91b60de1c1b5f12616b5a4d64fb59b7a3ab55bb435b5582c3e
  | 7, 30 => 0xc21e179cc21db6f2c1f6f43ec1ef4465c1e6d52bc1d83ae8c1bd966dc18604b2c17e92afc17a63ddc1609695c153693cc13b6b54c1322c55c1275bc5c112eb68c10ff2eac0e62d03c0c99b53c0ad0e6bc0aad342c0979772c07bc497c047c27ec041c7fec03c5ecdc029304ac01867f9bffec577bffe1095bfee87bcbf9f4a40bf9a88d3bf96f89dbf82158cbf4c849dbf3fd4d6bf3a9d18bf16cc31bf127549bf071140bed35d5dbe8be309be568689be455becbe0edd4dbdfd3ea6bda6d551bd9f2fcabd824d5ebd816734bd7b3ee4bd67066dbd635636bd56e148bd482c64bd3c256ebd166e26bcd86f7ebcb499b3bc7c18cebc62989dbc53f60abc4b637f
  | 7, 31 => 0xc7f61b65c7e261f9c7d6f5bac7d6cdfec7d422b1c7a849aac7846e85c76058dbc719b769c6ce09bdc67ed741c66feddcc65ac91bc639282cc61f94d5c61e73d1c5fce653c5f95e5cc5f8d7a5c5c6048cc5c38ed1c5c1ba04c5ae8edbc59b4121c5850d05c57678aac56630fac55a2346c537b917c53386e3c5321e52c53154c8c52bd675c522a6e1c50741ccc506b13dc4a55fa2c4a27a40c47e3942c47709d4c463f80ac45af3f8c4552337c4497720c43e23fcc42598aac3ec82f8c3e35657c3a53f24c33df6e4c33a5035c3246cf4c31e1ff9c2d5e48fc2d18c7bc2ac51bfc2aac395c2a9caabc2a5a972c2938dd3c2931cfdc25696b2c24e5a2fc244f79f
  | 7, 32 => 0xce763cc4ce2a00c4ce229952ce21b9b5ce21b05ace143b7dcdfef3fbcde4a846cddc2cc9cdd1fc9ccd9d804ecd88ff95cd88a925cd886acdcd7b9949cd7830fccd679067cd3d5fe9cd2dcdf1cd1e72efcceb452accc662e4ccb0237dcc9c318dcc88d239cc669e25cc493475cc478247cc3dd6abcc3ce952cc15e770cbedf5bbcb82671bcb308965cb214f4fcb05e4b0cb03894ccaeb4cdecad67017ca9d12e7ca8794b4ca4e20e1ca2017aeca100e84c9ca2314c994b0ecc98ecf11c952a32ec951df9bc945605bc9434c31c941ff93c92853b7c90df1b9c8c84686c8bb1e6fc8a5f2a2c89102e4c861f688c83e3575c825cba5c813aa97c80901c9c800b15f
  | 7, 33 => 0xd43ee6d4d42cc3efd40d082cd4035e0ad3f0c7d1d3e51f19d3dcceafd3c8e790d3ab40f6d3a750bdd3a72901d39c51fed3984e2ad349a2bdd30e7a80d2c617f7d2bf91f9d2b1965ad275bea4d2218c4dd202a09cd1d9204fd1d4c5dad1b12bfdd1a91410d1a54692d16d7dc2d168923cd16747ead15ac8aad146d3add144a0a0d140a754d130158dd12ff64bd10f5981d10a9143d1012d1bd0f9b3c2d0e8f49cd0e5cc5ed0c39573d0af28cfd0aad1dcd0a2f2ecd0942b99d0563805d045cd86d0298d22d02833bad008803ed0070b00cfb91ec9cfb41cb4cf8088dccf407144cf1008b0cf0cfdf0cf007eb0cefcf6b9cee74e3ace860bb7ce85770ace7c4248
  | 7, 34 => 0xda208f12da17b84ad9ec8cf9d9c529f5d9baf25ad9adeb45d9a24d22d9a07129d98405e5d969bdaed963865ed95c77e4d9541a87d92f797bd90dbaecd8c55910d8c49050d8c02ba6d8b3a6c1d899d53fd83d9c09d8233b4ed8124109d7cd678fd7b762f6d7a57b10d79fc674d74b9fccd73a597fd739dc77d72631afd723b091d6ecf6dfd6cee20ad6825bf9d6751751d670a0d3d66a4724d65bff9ad654ba97d64c5e49d63f6913d63718a9d633f60ad63167d1d621e117d6132763d6076318d6058af0d600bbaed600ba5dd5fe0f03d5cb5d14d5c22955d5b7f70fd568b0f1d5221d85d4ac1b9bd4a41cafd4a27a0dd46a395dd45d71fcd45cea96d4467142
  | 7, 35 => 0xdee2857ddedfcd84de6f68a2de635fcdde50faa1de495e59de4894d4de1a2cf5de1622acde096a95ddf1c139dda7b50cdd8c6fafdd777b33dd6ea5dadd5f9754dd4a099fdd48edc6dd455094dd4169eedd3d3700dd375138dd23eededd1f7e3fdd1950dedd191330dcda2a33dcda0277dcd3cf97dcc11cffdca64ce1dca5f28adc9f5b07dc823029dc348dbadc2a033fdc198727dc185a64dc02a276dbef145fdbc2816ddbbe72bfdbbbd8b2dbb49797dbb46fdbdba99926db8b9fa6db8828b0db80ec10db70e853db6cb036db620d20db5d52acdb57c61adb5596eadb3e4505db2656a1dae8fa02dad63e3ada88417eda79ad23da706628da4d867dda222d67
  | 7, 36 => 0xe4f43369e4d7559fe4cb9d88e4ae3a4ae4a0859ae48c223be485ba91e441dd62e43165f4e403b329e4002b32e3f6a68ee3f062c0e3e115d3e3d9d697e3aa4360e3a2571ce392bed3e354e3a5e33adfc3e33ade0de329c42fe31ab5a9e316bd54e2f08521e2e25028e2c2be6be2b088c6e2a5312be2a40986e293de15e243d4c0e2358846e2269ec9e2134819e1ee79a3e1e899f6e1d906c6e1d46842e182e072e17f25fde144e1cae13de105e13cfe9de13c0a65e123dac1e0f8803fe0cf0ae9e0a04c60e07037d5e05786c3e02fe6a6e02ea024e0277a65e01c9ac7dfdd4bbcdfc005fcdf7e4a35df739917df56673fdf4ebc90df358e02df0e1470deea97d0
  | 7, 37 => 0xeb7388ebeb477ce2eb0a9791ead19e9beac73b67eab89a10ea993233ea86bbddea8212b6ea5ac554ea4dbb54ea2c7e8aea2a57a9ea0dd1faea04f79ae9d2a346e97ea80fe97b99cce965b42be9615dc4e95de944e92cd22be9061e23e8d49d57e8bdf12de8b96856e8773174e86fde28e84acca2e83f0724e83af8b5e807dd8ce7ff7344e7e1bd1ee7e15f41e7ce666ee7bf7392e788a9efe7889a4fe779f7cae776c717e74256dbe6e9c486e6cc7cd7e69c1567e670b23be668c321e65dfd23e619fd63e603d098e602ac70e5fce83be5eb0704e5d3c32de5abbc3ae5840e29e57f5db4e5714e56e56d3d5be5661d35e53031e4e52a800ee519a276e4fa7372
  | 7, 38 => 0xf13e1ccef0f635b8f0eb88a8f0e6f45bf0ca90eaf0c94cbff0c5b5e6f0b3f493f0b3b958f0af8180f08ed41ff0804fb8f0759afdf05a6807f05630cdf033ef0af008d9a9effe0a6feff5c473efd50b66efb97255efa14faeef660c43ef5f6388ef2bee39ef23c38bef189e53ef03871eeefdf988eeefc172eeaa9cb3ee9f484bee9ecfa0ee95e064ee936416ee893859ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebedbe51e7edb1d2a7ed8889f2ed853575ed2790bbed0991efece089b5ecd489f7ecb0f16cec63bf3bec4ed445ec48cf8fec296628ec20b726ec1a5c24ec1a55b1ebf8487bebf02b58ebcdba36ebc656c8eba62559eb8a2c20eb795483
  | 7, 39 => 0xf6ba9977f6a6a6fdf6a56695f6819ca5f665e77af65f197bf64e45d9f5ef30d3f5c9ffdaf59c2682f574474bf55cc17ef55246cef523895df51b9b1bf4fcfb72f4f61812f4df953bf4dc82a0f4d3bca8f4cad83af4c76597f4c4b163f4b673faf4b52652f4a87c20f494a606f48dc47df481db33f47d578cf4737d4cf4694b06f4628877f43424c9f4216b0bf40e2feef3e928d1f3c3f0e4f3ba0ee0f3b3c8cff380d692f335e1abf32ad085f2db4fabf2c866d9f2967310f28e22a6f264f621f26323a3f25e5fc3f25c94edf2536c16f24d3e18f2467e6df2366f09f234ecb7f20accbaf1ee5b8bf1e57f38f19ff405f19517eaf1825f0cf160cdedf1474d74
  | 7, 40 => 0xfc5978d2fc23983dfc1f910ffc09642efbb3eaeffb9fd784fb8547f4fb7d8017fb7b65c8fb71f144fb619c8bfb4c067bfb44f4a7fb3c12e1fb34167ffb3400ebfb1d43cffb0e9d19fb0291e7faebec65fad4f1fafacdb0a8fac0a2e2faa06856fa96f7fdfa73d564fa6d2ca9f9dc8960f9d88315f9c94e43f992519bf968ac25f9573119f94cd436f94511dbf93ef3d4f906bdb1f905cab7f900f0f7f9009b8bf8f9f519f8d54773f8d3c12bf8bf6ecff8b68fc1f8aa079bf87c35dcf8604d8ef85763bff853768ff7f01294f7c4f1aef7aedcd5f7ae3510f7a09d8df76c416df76bee8ef766e720f7481018f7454094f71cb87af6cd4f05f6be407ff6be1b59
  | 7, 41 => 0xffed5e5cffe8da52ffe836c7ffdf9f6affd52eb8ffcfb59fff8e117aff797c13ff71ab92ff6babe3ff68985bff49b02fff206256ff0e5f39fefc7330fed01455fecbfde1fecbb93dfeb05e48fe8e9fb3fe6a0aaffe611dbdfe0093cffde4a316fdac0e7dfd9c6aa0fd75bc15fd3f3366fd3b8b21fd1e2335fc86c718fc79fb90fc792c06
  | 8, 0 => 0xab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09bf261d09b19a350958a75709362f25092d7b59090539cd08f35af2084ce464082f42f207db97c807c4f17b078c2302072f7f9a06f8520306eb5efe069910f8068a02260650719206313f630630f1ee0611f02b05dedabf0542e9eb05133d1404f8aa7204f0cf2c04c06354048b09aa0455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d03022591170207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b009aa86a0028e6e600274461002734cd
  | 8, 1 => 0x1526407d14e4c63814a557e01472a59a14675938143b447a13f1825713e03d4013d5d67113b9b2991398ef501383d228137f559c13741cbf13525e1413172ba712dcf80212d340b412afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f105fae6e100673930fd78a7a0fc3b1df0f5b4b4d0f4b63b70f3ad1d20f3808bd0f0eb80d0ebf39420ea43b7c0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d1f0d050ce9471e0cd5cba30cd062b30ca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90c3965cf0bfe0a830b0609310adca4e30abeb7b1
  | 8, 2 => 0x227957f7224ab559217a73ff213adaef211ed87820e76f1520e0c95520d53b2f20d44a15209f67772073dbac204a082920413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e6c691a1e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51ac0a6871ab270b81a8a871e1a69146e1a64ce491a3c9bce1a19358c1a0a904719d9378519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc18a1d5221884162217d0b1b817beeb92179e9253168f19c1165c07191634e8be15ecdf7b15c9f8f4
  | 8, 3 => 0x2c6d94d32c6412602c54b4db2c1b908a2c07c3d52b7606152b6edaf12b6276682b61d0852b57d14a2b1fd4852af013f42adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2993b03c294880552946da27292cd5a028f77bf628e43b1e28e371b928d33cda28c93b4a283e128927b71d742795f4ba278bc2742770017727335ae826e82b012651bd6226404a90263c19f42629e4ba2617efd52603f20d25eb3ab625c7729b25b8ea7e25b09a14257f0c5b254a64ef252c39f925050bbd247c3e7f24582c84242898c82406283b23d66c0123d4433c23c8f7f1237cdf7523511c7e22cbe4a522a83ace
  | 8, 4 => 0x38e1339038b59803386f3fd637db8c59379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336650291362d840b360eea82360b263135d77e8e35d682b235a63ddb357b3705351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7330fd5ca32f7a62632ebe777326090e2322fe9df321af5983211bcff31e4c1ee31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352efb36e42efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342c76797b2c75d4d2
  | 8, 5 => 0x43ce3f714328eb01431145a443007ac442a966054299814b4273a13c426ce2424210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa4157e95441579f7d4129e34b41082a1640fbaa5140cb005240bb7374404f1c0b404bf1994005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f22939f3eeef4383ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13dc259163db6d5af3d79f0be3d64d1663d5b38783d421e443ceb48163c82caf53c7335f03c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b6203c23ac240543ab903833a93fdb63a909cad3a5d6d8d39b9f00639b5888339a40a0839a231d33958a0f3394fb8b4392c4c5d
  | 8, 6 => 0x5214412e520cb61851e8ca4851b693ab5169f3c25146eedb50f2b44d4fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b9d19a84b8bd0864b7de2204a46c8134a3e12424a225d604982a83a497468f248c49ed048812873487a726248729a87485d335648262bfc4824f9f147b97a1f47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a7880d467d24f34674aa7a466ebc01465f8381462e36a1462a81b7460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444cc331244a1f9124464ac9d
  | 8, 7 => 0x5e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2960755d2251fb5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5c2d31435c2887bf5c19f3645c09abb45c0969285bd7019d5b642e405b104e755b0a368f5b03cc9f5ad971495abc8ed05ab1743c5aa50f235a9e160e5a659f515a3189ca59e10fc758d9d41758afec955843cc14583fe4dd57b36da45709eed656f6dacc56e8bb2356cab36256bc14ea55802c59555817c955432b3054faa4b6548865cf547a381d53f686ff53f2a6e153af9a6d53ad0ab153a138d5536d36bc52f4ce4052d9dbb352c743405288adbf528778155263dbb45259d3f6
  | 8, 8 => 0x6ad2bbe86aad1ab56aa6156169a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd6820446d6810f87c67fe436467fd978d67c38335679d2e7c6718f764670c27f966a00faf668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d018564ea79b1648b31c7642c250c641f1403640b0b2163edca6b63e0daa3638ebfe46379968f632cf89862e4a82462e1516562df2e226256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed814615ec4e522
  | 8, 9 => 0x757993917546e97a7506df3b744b2fc67433b9e77432ac4a74202eff73f2d57473ed845973e2a59b73d8428573d6544573c806ee739aba4d737eae2a7349f80672f0848b72de8bd97265fc277261ed79724be98d723112c2722f1a60716e180b712eded37124643070c409cc709f29e0709007b3701382ee6ffb47d66ff842d26fe72bac6fe334a96f96aa0c6f7703606f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66e6019a66def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db
  | 8, 10 => 0x7fd0a08c7f4e6f717f3218677f1aac2e7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17dc3de7e7dbe67387d8efbe07cd1c3137caee35a7c6652a27c64df8a7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af7a32246e7a0189a879eed83c79eac4a4796de2c77947844078bbf1df789c2ad678684b4e781bbe887761408c775fe21d7703944876f5200b76ce8273768084537656ba3b7646b1b3763302ef7610422375f5044775ae762f75a33844757c98e9
  | 8, 11 => 0x8d0962348cf9d90f8cf5db518ca08ee28c11d1b58bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af104c38aebb8cd8addefd28abc432d8ab1aaa88a80765f8a59084f8a31c075891d8b73890870db88d988be887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a7812869920c38679d8ee863e8dca860986fd85e9baae85d3cf8785618e7785096e7584c7ef0684a4eb09848e733984833e2e84554d6183a2a3aa8379858d8335bccb8319792382d244e082bdd06b82912c53826e74648269d1828245fc6c81a96b4a81825f1680f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fe33ba2
  | 8, 12 => 0x9980045f99563c299953801d98a02c33988a940b9856c76d9838f144980b9786973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d9676bde995f6170295beaa369575775e956f33f79501a08594c2039894a40e8994964da39462b9ff94354ce0942285489403e07a93ef512a936e5d7d92e0a5cc92c712f792b76c1d925f47ca924c0e4492271bc392251e769223913491d4f78c916cbbed913ca0a89117501e90f3b9b090e558af90bdf75290bb5efa906cc8fd9052b663904481bd9016997d8fd5b8278f7e85b78f532f108f50254b8f0d1f5a8f07ff298e53f6198e51afca8dc667328d9263128d8d8c8c8d7d2b808d7050208d6196138d1ef301
  | 8, 13 => 0xa641cd3da6132c8fa5b90342a5979a20a570bcdca54897d8a53e5d47a51d260fa5131d6fa4c972f6a4b1058ea477a994a4219285a3bc95ada381d7eaa37e26e0a2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1dd5d1fa1227608a11191f4a0d911b6a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f796eda9f7083209f665d639eb37de09e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9cc887c49c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb
  | 8, 14 => 0xb1b9b89cb1aaa775b1835a13b12b8a76b1209a82b0ba412eb02a5e0aafe6373aafb0dd90afb0ccd5af1e1cf4af18598aaedf1bd4ae42d19aae320383ae13f666adeac070ade478c5adb40031ad59fbe6ad3efc7bad0ecbffacd12ef0ac905a35ac857047ac6a2aeaac36fad4ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faaa0ea173a9dcb0daa9873909a9167427a8f285a3a87d0737a86d7689a854886da850758ba8249728a81cf1a1a7d86a90a7d6ccb2a7b6a8d1a7b45779a787170ba7451c10a7325707a729c84aa6ccf1cda6c36e48a69ea38a
  | 8, 15 => 0xbe137c31bdadf2e6bda79e73bd919daabd343ab3bd29a123bceb6dddbcd86f7ebca839f7bca76cc7bc61b383bc493651bc358b80bbec2fc5bbe65413bba1d803bb73ec4ebb314856bb004d94baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b9b6b765b94a71c2b917cd8fb91526ddb8acea46b8a6039ab893fc46b873dd03b7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db64c94f2b5f3d32ab5c96880b54ee1f2b5416367b521d7e2b3a73663b398956eb38bd90ab38388a0b36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b288bb04b2840b19b270e6dfb21132e4b1c7f7b8
  | 8, 16 => 0xca6f605dca5fb61aca4e20e1ca247a61c9eba3e0c95ae30ec93813c2c89dcc01c88e04d1c8056c20c7d6cdfec7ca2bc0c7a1eb60c78ef939c74fc98cc749d4ecc712a95cc6d9260ec665ab70c65c11b6c5d12534c5bd75a7c5abd254c57678aac56e85b2c541960cc4fea445c4c3a943c4a0b612c439c78cc401c7bcc3fbbc62c3db673fc3c94e1ec397ce49c35c2706c31a71ffc30c1d85c2f82f95c2938dd3c2797b39c25b793ec24a4dcbc24687fbc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c188a4c0c1162fb5c0b1d38bc05ae385c01f313fc007f3c7bffa6377bf45b7d7bf043721beeed9bebe9151c1be46a967be3cff8dbe33af47be28080d
  | 8, 17 => 0xd63718a9d621e117d6069045d5a17579d57b2f68d5785759d56e1b5dd54d50f2d544fd3ed513ef94d4f48d21d4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd3360f72d3261dd9d303e22ad2ffd68cd2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd18f0176d170931fd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3cfe6e6c3cfe6bf07cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cd2c68a3cd221a8cccf611f9ccaea0ebcc498e70cbeb459bcbc2a3a1cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944
  | 8, 18 => 0xe145aa89e144e1cae11b01c6e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4dfdbee33df995cf2df80c0bcdf7e4a35df752a01df632782df3590d5df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcda0277dcae7700dc73032bdc400327dbfc84aadba8f6f6db9cc1d4db6181a4db22e5a3db1f1e4fdb194a79db1011a3daaf06cdda79ad23da67937eda3e4308da3bba91d9d7a6ccd980a4dad96314cbd92f797bd90dbaecd909a4cbd8bf007fd8a058a1d866e599d8233b4ed7a55292d76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd6cc961cd64c5e49
  | 8, 19 => 0xef56e089ef463ff4ee9ef714ee936416ee5c5056ee43f5cfedd61869edc89cd9ed4cb68ced235708ece089b5ec628b55ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb693e5bea8212b6ea5ac554e9ece1f0e9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e90c618ae905cf20e815afe5e7f270b6e7b46f4be7a23e5ee79942e3e7919837e7489cb8e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e5b9d19ce5b3348ae56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e47b830ae4491768e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e25122e0e2409462e1daa23be1b418c1e1693461
  | 8, 20 => 0xfb692170fb443382faea3f8cfa551912fa46cffdfa3b72c5fa15893bf9f4cbb4f9305a69f891dd94f886cad6f83aaf27f8213c27f7e6f7f4f7e43a7df7c4f1aef7705476f6ba45b7f6b1a46cf65cc7a3f65a6128f649ea54f5fca222f5d284e5f5c820e0f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4a87c20f43ab31cf42190f3f412b20ef3f7ad9df3e99500f3af6996f39a63bcf2d80fa1f2d2750bf2becd6af28e22a6f2806609f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0cb414af0ca0198f0c94cbff0c1a738f09d6ea6f09436cef07ed1b1f02010b5efced22eefa70086ef8f5aa1ef83ac5cef602a22
  | 8, 21 => 0xffdc5800ffa59132ff6babe3ff42f187ff26a433ff1600c5ff11ddb5fea82cddfe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc566e63fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaa000000000000000000000000ffff0000ffff00000000000000000000eaeaeaeac0c0c0c00000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f00000f0f00000f0f00000f0f00000ffffaa00ffffaa000000000000000000c0c0c0c0c0c0c0c00000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000f0f0a0a000000000f0f0a0a000000000f000f000f000f000f000f000f000f000f0f0f0f000000000f0f0f0f000000000ffffeaeac0c0c0c00000000000000000ffff0000ffff0000ffff0000ffff0000f0f0e0e0c0c0c0c0f0f0a0a000000000
  | 0, 2 => 0xf0c0e0c0c0c0c0c0f0c0e0c0c0c0c0c0ffffaa0000000000ffffaa0000000000ccccccccccccccccccccccccccccccccffffeeeeccccccccffffaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f1f1f3f3f3f3f0f0f1f1f3f3f3f3fffffaaaa00000000ffffaaaa00000000f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00000000000000000ffffeeeecccccccc0000000000000000cccccccccccccccc0000000000000000f0f0e0c0c0c0c0c0f0f0e0c0c0c0c0c0ffffeecccccccccc0000000000000000ffffffff00000000f0f0f0f000000000eaeaeaeac0c0c0c0e0e0e0e0c0c0c0c0
  | 0, 4 => 0xea00ea00ea00ea00fa00fa00fa00fa00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffff000000000000ffff000000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffaaaa00000000f0f0a0a000000000ffffeaeac0c0c0c0ffffeaeac0c0c0c0ff00ff00ff00ff00f0000000f0000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xffffaaaaffff0000ffffaaaaffff0000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ff00ee00cc00cc00ff00ee00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffaaaa00000000ffff000000000000f0f0e0e0c0c0c0c0f0f0c0c0c0c0c0c0ffffaa00ffffaa00ffffaa00ffffaa00ff00ff00ff00ff00f000f000f000f000
  | 0, 6 => 0xff00aa00ff00aa00ff000000ff000000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff000000ff000000ffff0000cccc0000ffff0000cccc0000ffffff00ffffff000000000000000000ffff0000ffff0000f0f00000f0f00000ffffaa00ffffaa00ffff0000ffff0000
  | 0, 7 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f00000f0f0000000005555ffffffff00005555ffffffffffffff00ffffff00ff00ff00ff00ff00ff000000ff000000ff000000ff000000ffffaa0000000000ffff000000000000ffffaaaa00000000fafaaaaa00000000ffffeaeac0c0c0c0ffffaaaa00000000
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00fa00e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0fffffafaf0f0f0f0000000000000000000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaa0000000000000000ffaaaaaaffaaaaaaff000000ff000000f0f0c0c0c0c0c0c0f0f0000000000000ffffffff000000000000000000000000
  | 0, 9 => 0xfa00ea00ea00ea00fa00ea00ea00ea00fa00fa00f000f000fa00fa00f000f000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffc0c0c0c000000000000000000000111133333333ffffffffffffffffeac0eac0c0c0c0c0eac0eac0c0c0c0c0ffffaaaa00000000ffaaaaaa00000000ffffaa00ffffaa00ff000000ff000000
  | 0, 10 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f00000000000000000ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0f0f0a0a000000000ffffaaaaffff00000000000000000000ffff0000ffff0000f0000000f0000000ffaaaa00ffaaaa00ff000000ff000000
  | 0, 11 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ffffaaaaffffaaaaffffaaaaffffaaaafa00fa00fa00fa00f000f000f000f000ff00ee00ff00ee00ff00ee00ff00ee00ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff00000000ffffffffccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000ffffeeccccccccccffffeeccccccccccf0f0f0f0f0f0f0f0f0f0f0f00000000055555555555555555555555555555555
  | 0, 13 => 0xffffffffffffffffffffffff00ff00ff00ff00fffffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0aa00aa00aa00aa00aa00aa00aa00aa00000055ff000055ff0000ffff0000ffffffff0000f0f00000ffff0000f0f00000ffffffff00000000ff00ff0000000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 0, 14 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00eaeaeaeac0c0c0c0c0c0c0c0c0c0c0c0fffffffffffffffff0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff0ffffeaeaffffeaea0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c0fafaaaaafafaaaaaf0f00000f0f00000
  | 0, 15 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffffffcccccccc0000000000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffffff00ffffff00ffff0000ffff0000ffffaaaaffffaaaa0000000000000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0c0c0c0c0c0c0c0f0c0c0c0c0c0c0c0
  | 1, 0 => 0x3030303030303030303030303030303033333333333333333333333333333333ffffaaaaffffaaaaff00aa00ff00aa00cccccccccccccccc8888888888888888ffffeeeeccccccccffffeeeeccccccccff00ff0000ff00ffff00ff0000ff00ffaaaaaaaa00000000000000000000000000004444cccccccc00004444cccccccc
  | 1, 1 => 0xffffffff00000000f000f00000000000fafa0000fafa0000fafa0000fafa0000fffffafaf0f0f0f0fffffafaf0f0f0f0ff00ff0000000000ff00ff0000000000ffffff00ffffff00ffffff00ffffff00ccccccccc0c0c0c0ccccccccc0c0c0c0eeeeeeeecccccccceeeeeeeeccccccccffffaaaa00000000ff00aa0000000000
  | 1, 2 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffaaaa00000000ffffffff00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffff0000000000ffffff0000000000f0f0f0f0c0c0c0c0f0f0f0f00000000000ff00ff00ff00ff0fff0fff0fff0fffffffaaaaaaaaaaaa0000000000000000
  | 1, 3 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff0000fcfc0000fcfc0000eaeaeaeaeaeaeaeafafafafafafafafa0fff0fff0fff0fff0fff0fff0fff0fff00000000ffffffff0f0f0f0fffffffffcccccc88cccccc88cccccc88cccccc88
  | 1, 4 => 0xfffffffffffffffff0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000aa55aa55aa55aa55aa55aa55aa55aa55ffffaa00ffff0000ffffaa00ffff0000ff00ff00ff00ff00f000f00000000000cccccc00cccccc00cccccc00cccccc00ff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 1, 5 => 0xffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffff00ff00ff00ff00fff0aaa0fff0aaa0fff0aaa0fff0aaa0ff00000000000000ff00000000000000000055550000ffff000055550000ffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffaaff00000000ffffaaff00000000
  | 1, 6 => 0xaa00aa00aa00aa000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0f0f0f000f0f0f000f000f000f000f000ffff0000ffff0000f0f00000000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffccccccccccccffffcccccccccccccc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0faa00aa00aa00aa00aa000000aa000000ffffffffffffffffffff0000ffff0000cccccccccccccccccc00cc00cc00cc00151515153f3f3f3f151515153f3f3f3ffffffffffffffffff000f000f000f0000000ffffffffffff0000ffffffffffffffffeaea00000000ffffeaea00000000
  | 1, 8 => 0xfffffafaf0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaffff0000ffff0000ffffaa8800000000ffffaa8800000000ffffeeeecccccccccccccccccccccccc000055ffffffffff000055ffffffffffffffc0c0c0c0c0c0ffffc0c0c0c0c0c055ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ffff00ff00ff00ff00
  | 1, 9 => 0xffff0000f0f00000f0f00000f0f0000000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00fff00ff00ff00ff00fc00fc00fc00fc00fffff0f0fffff0f00000000000000000ffffaaaaffff0000aaaaaaaa00000000ffffaaaa00000000ffff888800000000
  | 1, 10 => 0xaaaaaaaa55555555aaaaaaaa55555555ffffffffffffffffffffaaaa00000000ffffcccc00000000ffffcccc00000000ffccaa88ffccaa88ffccaa88ffccaa88eaeaeaeaeaeaeaea0000000000000000ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f0f000f000000000000f0f3f3f3f3f3f3f0f0f3f3f3f3f3f3f
  | 1, 11 => 0xffff0000ffff00ffffff00ffffffff00ff00cc00cc00ff00ff0000000000c0c0c0c0c0c0c0c0f0f0f0f0c0c0c0c0fffffafafffffafa0000000000000000ffffaaaa00000000ffffaa0000000000ffffffffc0c0c0c0ffffffffc0c0c0c0eac0eac0eac0eac0eac0eac0eac0eac0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 1, 12 => 0xccccccccc0c0c0c00000000000000000aa80aa80aa80aa80aa80aa80aa80aa80000000000f0f0f0fffffffffffffffffffffeeeeccccccccffffccccccccccccaaaaaaaa00000000a0a0a0a000000000aaaaaa00aaaaaa00aa00aa00aa00aa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 1, 13 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa000000ff000000ffffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0f000ff00f000ff00f000ff00f000ff00fcfcececccccccccfcfcececcccccccc0000ffffffff00000000ffffffff0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0eaeaeaea00000000eaeaeaea00000000
  | 1, 14 => 0x555500005555ffffffffffffffffcccccccccccccccccccc8888cccc8888ff00ea00ff00ea00ff00ea00ff00ea00ffffffff00000000f0f0000000000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffaaa000000000ffffaaa000000000
  | 1, 15 => 0xff00ff00cc00cc00ff00ff00cc00cc00cccccccc00000000cccccccc00000000aa00aa0000000000aa00aa0000000000cccccc00cccccc000000000000000000eeeeeaeaccccc0c0eeeeeaeaccccc0c0ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000ccccccccccccccccffffffffffffffff
  | 2, 0 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000005555ffffffff0000fffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffaaffffffaa00000000000000003f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaa5555555555555555f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 2, 1 => 0xcccccccccccccccccccc888800000000ffffffff00000000fcfcfcfc0000000000ffffff00ffffff00ffffff00ffffffffffaaaaffffaaaaffaaaaaaffaaaaaacccc8888cccc8888cccc8888cccc8888ffffeeeeffffeeee0000000000000000ffffcccccccccccc00000000000000000f0f0f0f0f0f0f0fffffffffffffffff
  | 2, 2 => 0xcccc0000cccc0000cccc0000cccc0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffff0000ffff0000ff00000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffff00ff000000000000000000ffcceeccccccccccffcceeccccccccccff00ff00f000f000f000f000f000f000eaeaeaeac0c0c0c0aaaaaaaa00000000
  | 2, 3 => 0xffffffffffffffffccccccccccccccccffffff0000000000ff00ff0000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ff00fa00f000f000ff00fa00f000f0000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc33333333333333333333333333333333ffffffffffffffffffffccccffffccccffffccccffffcccc
  | 2, 4 => 0xfa00ea00fa00ea00fa00ea00fa00ea00999999999999999999999999999999990f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffaaff00ff00ffffffaaff00ff00ff00aa0000000000ff00aa0000000000aaaaaa00aaaaaa000000000000000000ff00ff00ff00ff00ff00aa0000000000
  | 2, 5 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffff0000000000000000000000ffff0000ffff0000ffff0000ffff00ffffff00ffffff00ff000000ff0000000000ffff0000ffff0f0fffff0f0fffffcccccccc33333333cccccccc33333333ffffaaaaffffaaaacccc8888cccc8888ff00fa00ff00fa00ff00fa00ff00fa00
  | 2, 6 => 0x1111333333330000111133333333ffffccccccccccccffff000000000000eaeaeaeac8c8c8c8eaeaeaeac8c8c8c8fffffffffffffffff0f0f0f000000000ff00ff00ff00ff00ff00aa00ff00aa00ffffbbbb33333333ffffbbbb33333333ea00ea00ea00ea00ea00ea00ea00ea00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 2, 7 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaac0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0faf0aa00faf0aa00faf0aa00faf0aa00ffffffff0000000000000000ffffffffccccc8c8c0c0c0c0ccccc8c8c0c0c0c0ffffaaaaffff0000ffff0000ffff0000aaaaaaaaa0a0a0a00000000000000000
  | 2, 8 => 0xffffaaaa00000000ffffa0a00000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffeeee0000eeee0000eeee0000eeee0000fafaeaeaeaeaeaeafafaeaeaeaeaeaeaffffaaaaffffaaaaaaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f033333333333333330000000000000000
  | 2, 9 => 0xfafaaaaaf0f00000fafaaaaaf0f00000cccc888800000000cccc8888000000000f0f0f0fffffffff0f0f0f0fffffffffcccccc00cccccc00cc00cc00cc00cc00ffff0000cccc0000ffff000000000000aa00aa00aa00aa00a000a000a000a00000ff00ff00ff00ff00ffffff00fffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 10 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00eeeeaaaacccc0000eeeeaaaacccc0000aaaa5555aaaa5555aaaa5555aaaa5555fafafafafafafafafafafafafafafafaffccffccffccffccffccffccffccffccffffaaaaffffaaaafafaaaaafafaaaaa0000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff0000
  | 2, 11 => 0x55005500550055000000000000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffaaaaaaaa0000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffccccccccffffffffccccccccffffffffffffffffffffffff000000000000aaaa0000aaaa0000aaaa0000aaaa
  | 2, 12 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaffff5555ffff5555ffff5555ffff5555000055550000555500005555000055553333333333333333222222222222222200000000ffff000000000000ffff00005500550055005500ff00ff00ff00ff00ffffaaaacccc8888ffffaaaacccc8888cfcfcfcfcccccccccfcfcfcfcccccccc
  | 2, 13 => 0xfffffffff0f0f0f0fffffffff0f0f0f0aa00aa00aa00aa00ffffffffffffffffffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaafcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000ffffffff0000ffffeeeeeeeeccccccccaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 2, 14 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000ff00aa00ff000000ff00aa00ff000000aaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffff
  | 2, 15 => 0xffffaaaa00000000aaaaaaaa000000008888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffff00ff00ffffffffff00ff00
  | 3, 0 => 0xf0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffaa00ffffaa00aa00aa00aa00aa00ffffaaaafafaaaaaffffaaaafafaaaaaffffffaaffffffaaffffffaaffffffaa555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffff
  | 3, 1 => 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0aaaaaaaaffffffffaaaaaaaaffffffffffccffccccccccccffccffcccccccccc0000aa000000aa000000aa000000aa00f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0fffffafafffffafafffffafafffffafaaaaaaaaaaaaaaaaa8888888888888888aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
  | 3, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa000000000000000000000000000000000f0f0f0f0f0f0f0f55555555ffffffff55555555ffffffffffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 3, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000c0c0c0c0c0c0c0c0c000c000c000c000aa00aa0088008800aa00aa0088008800ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa88888888
  | 3, 4 => 0xcfcfcfcfcfcfcfcf0000000000000000bbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f000000000000000000f000f000f000f000f000f000f000f00fa00aa00fa00aa00fa00aa00fa00aa000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0fffff0f0fffff0f0fffff0f0fffffaaaa0000aaaa0000aaaa0000aaaa0000
  | 3, 5 => 0xffff0000fafa0000ffff0000fafa0000ffffffffccccccccffffffff00000000f000f00000000000f000f00000000000ff00ff00ffffff00ff00ff00ffffff00c0c0c000c0c0c000c0c0c000c0c0c000cccccccccccccccc88888888000000000000000000000000fffffffff0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 3, 6 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f055555555ffffffff0000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffffffffccccccccccccccccccccccccffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ff
  | 3, 7 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ff00ff000000ff00ff00ff000000ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa30303030303030300000000000000000aaffaaff00ff00ffaaffaaff00ff00ff
  | 3, 8 => 0x5050505050505050505050505050505ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaffffffff00005555ffffffff00005555aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0cccccccccccccccc
  | 3, 9 => 0xeeeeeeeecccccccc0000000000000000aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaeeccaa00eeccaa00eeccaa00eeccaa00fffff0f000000000fffff0f000000000aaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 10 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aa00aa00aa00aa00aaaaaaaaaaaaaaaacfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffaaaaaaff000000ffaaaaaaff00000055555555555555550000000000000000cfcfcfcfcfcfcfcfccccccccccccccccd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5ffffffffaaaaaaaaffffffffaaaaaaaa
  | 3, 11 => 0xaaaaaaaa00000000ffffffff00000000ffffaaaaffffaa00ffffaaaaffffaa000f0f0f0f0f0f0f0f0f0f00000f0f000055ff55ff0000000055ff55ff000000000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030
  | 3, 12 => 0xffffaaaaff00aa00ffffaaaaff00aa00ff005500ff005500ff005500ff0055000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f55005500550055005500550055005500ffffaaaaffffffffffffaaaaffffffff1111111111111111111111111111111155555555505050505555555550505050fe00fe00fe00fe00fe00fe00fe00fe00
  | 3, 13 => 0xffffaa88ffffaa88ffffaa88ffffaa8800000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030ffaaffaaffaaffaaffaaffaaffaaffaa
  | 3, 14 => 0xff0fff0fff0fff0fff0fff0fff0fff0ffefeaaaafefeaaaafefeaaaafefeaaaafffff0f0fffff0f0ffff0000ffff0000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaa
  | 3, 15 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa0000555500005555555555555555555503030303030303030303030303030303ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 4, 0 => 0xff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00ffffeaeaffffeaeaffffeaeaffffeaeafffffafa00000000fffffafa00000000f0f0c000f0f0c000f0f0c000f0f0c000fcfcfcfcccccccccfcfcfcfccccccccc05ff05ff05ff05ff05ff05ff05ff05ff
  | 4, 1 => 0xccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffffffffaaaaffffaaaaffffffffffffffff5500550000000000550055000000000055005500ff00ff0055005500ff00ff00
  | 4, 2 => 0xffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffffaaaaaaaa00000000fffffffffffffffff0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0
  | 4, 3 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa15151515151515151515151515151515aaaaaaaa00000000aa00aa0000000000fcfcccccfcfcccccfcfcccccfcfccccc0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555aaffaaffaaffaaff0000000000000000
  | 4, 4 => 0x55555555000000005555555500000000ffff0000ffff0000ffff0000f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffeeee00000000ffffeeee00000000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffff000000000fffffff000000000
  | 4, 5 => 0x33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ee00aa00ee00aa00ee00aa00ee00aa00f0f0c0c0f0f0c0c0f0f00000f0f0000000555555005555550055555500555555fffffffff0f00000fffffffff0f00000
  | 4, 6 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccf0000000f0000000f0000000f0000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaaa0000000000aaaaaa0000000000ccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff
  | 4, 7 => 0xffffffffeeeeeeee0000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffffaaaaffffaaaaeeeeaaaaeeeeaaaafffffffffffffffffcfcfcfcfcfcfcfcfafaeaeafafaeaeafafaeaeafafaeaea00000000000000003333333333333333aaaaaaaaaaaaaaaa8080808080808080
  | 4, 8 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffaaaaffffaaaaffff8888ffff8888ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffaaaaffffa0a0ffffaaaaffffa0a0fff0ff00fff0ff00ff00ff00ff00ff00fffff000fffff000fffff000fffff000aa00aa00aa00aa00ff00ff00ff00ff00
  | 4, 9 => 0xcc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff00ffffff00ff00ff00ff00ff00ff555555555555555544444444444444440000ff000000ff00ff00ff00ff00ff00
  | 4, 10 => 0xcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aafcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 4, 11 => 0xffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 4, 12 => 0xffffff0000000000ffff0000000000000000ffff3333ffff0000ffff3333ffff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00faf0faf0faf0faf0faf0faf0faf0faf000fa00fa00fa00fa00fa00fa00fa00faffffccccffffcccc0000000000000000aa00aa00aa00aa00aa00aa0000000000
  | 4, 13 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fffffffffaa00000000ffffffaa0000000000000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000aa88aa88aa88aa88aa00aa00aa00aa00f0f0f000f0f0f000f0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 4, 14 => 0xffff0000f0f00000ffff0000f0f000003333333333330000333333333333ffffffff00000000cccccccc00000000333333333333333333330000333300000000aaaa000000000000aaaa00000000bbbbbbbb33333333bbbbbbbb333333335555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff
  | 4, 15 => 0xff00ff00c000c000ff00ff00c000c000f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffff3333ffff0000ffff33330000550000005500000055000000550033333333333333333300330033003300
  | 5, 0 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000c0c00000ffff0000c0c0000011111111333333331111111133333333ff00aa00aa00aa00ff00aa00aa00aa00ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 5, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaff00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffff5555555555555555ffffffffffffffff
  | 5, 2 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000cecececececececececececececececef0f0f0f0fffffffff0f0f0f0ffffffffeeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf
  | 5, 3 => 0xffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00fcfcccccccccccccfcfcccccccccccccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 5, 4 => 0xffffffffcccc0000ffffffffcccc0000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa000000000000ffffaaaa00000000ffffaaaaffff000000ff0000ffff000000ff0000ffff5555ffff5555ffff0000ffff0000eeeeeeee00000000eeeeeeee00000000fffaaaaafffaaaaafffaaaaafffaaaaa
  | 5, 5 => 0xcccccccccccccccc8800880088008800ffff0000ffff0000ffff0000fffffffffaaafaaafaaafaaafaaafaaafaaafaaa00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c00000
  | 5, 6 => 0xffffaaaaffff8888ffffaaaaffff8888fafafafafafafafaf0f0f0f0f0f0f0f0eeeeaaaa00000000eeeeaaaa000000000000000000000000ffffffffccccccccffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffff0000000033333333
  | 5, 7 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff000f0f0f0f0f0f0f0f0f0fffff0f0fffff00000000aaaaaaaa00000000aaaaaaaafffffffffff0fff00000000000000000000055ff000055ff000055ff000055ffcccccccccccccccceeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 5, 8 => 0xff00ff33ff33ff00ff00ff33ff33ff3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0ffff5555ffff5555000000000000000000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 5, 9 => 0x55ff55ff55ff55ff0000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaa00aa00aa00ffffaa00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f000000000
  | 5, 10 => 0xffffff0000000000ffffff005544554455445544554455445544554455555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0
  | 5, 11 => 0xfffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555ccccccccccccccccdddddddddddddddd
  | 5, 12 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00aa00ff00aa000000000000000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0ff00ff00ff00ff00ff00f000ff00f000
  | 5, 13 => 0xffffffff00000000ffaaffaa00000000aaaaaaaaffffffff000000000000000000ff55ff00ff55ff00ff55ff00ff55fff0c0f0c0f0c0f0c0f000f000f000f000cccccccccccccccc00cc00cc00cc00ccffffaaaaffffaaaaffffaa00ffffaa00ffffffff00000000ffffcccc000000000000000000000000ffffffff00000000
  | 5, 14 => 0xfafaaaaaaaaaaaaafafaaaaaaaaaaaaaffffffffff00ff00ffffffff00000000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00fffffffff0c0f000f0c0f000f0c0f000f0c0f000aa00aa00ff00ff00aa00aa00ff00ff00ffffffff00000000fafafafa00000000
  | 5, 15 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffffffccccccccccccccffcccccccccccccc00005555555555550000555555555555aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 6, 0 => 0x55555555555555555555555500000000aaaaaaaa80808080aaaaaaaa80808080ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 6, 1 => 0xff000000ff00ff00ff00ff00ffff00f000ff00f000ff00f000ff00f000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f
  | 6, 2 => 0x55555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000c0c0ccccc0c0ccccc0c0ccccc0c0ccccfafaaaaa00000000fafaaaaa00000000aabbaabbaabbaabbaabbaabbaabbaabb
  | 6, 3 => 0x3f3f3f3f3f3f3f3f00000000000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00aa00aa00ffaaaaaa00000000ffaaaaaa0000000000005555000055550000ffff0000ffffffffffffffffff000000000000000000aaaaaaaa88888888aaaaaaaa00000000
  | 6, 4 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffffff0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffa0a0ffffa0a0aa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffcc00cc00ffffffffcc00cc0033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 6, 5 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 6, 6 => 0xffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa00fffffffff000f000fffffffff000f000ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 6, 7 => 0xffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0f0000000f00000003030303030303030f0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 6, 8 => 0xffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000eeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000fafa0000fafa0000aa00aa00a000a000aa00aa00a000a0000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
  | 6, 9 => 0xffaaaaaaffaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000033303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 6, 10 => 0xcccfcccfcccfcccfcccfcccfcccfcccfcfcfcfcfcfcfcfcfffffffffffffffffaaaaaaaa888888880000000000000000ffffffff00000000ff0000000000000000550055005500550055005500550055ffffff00ffff0000ffffff00ffff0000ffff0000f0f00000ffff000000000000ffff555500000000ffff555500000000
  | 6, 11 => 0xff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00fffffffffff0f0000000000000f0f0000000000000cccccccccccccccc0c0c0c0c0c0c0c0c0000000033333333ffffffffffffffffffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00
  | 6, 12 => 0xf0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0eeeeaaaaeeeeaaaacccc0000cccc0000c0c0c0c0ccccccccc0c0c0c0cccccccc00aa00aa00aa00aa00aa00aa00aa00aa
  | 6, 13 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffaaa0ffffaaa0ffffaaa0ffffaaa00000555500000000000055550000000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 6, 14 => 0xffaa0000ffaa0000ffaa0000ffaa0000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f05555555500000000ffffffff00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff
  | 6, 15 => 0xffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000eecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05
  | 7, 0 => 0xffccffccffccffcc0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 7, 1 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff00000033333333000000003333333300000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000
  | 7, 2 => 0xffff0000ff000000ffff0000ff000000ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f044444444444444444444444444444444ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000
  | 7, 3 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 7, 4 => 0xfffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffccffccffccffccff00ff00ff00ff00
  | 7, 5 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 7, 6 => 0xffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff88888888ffffffff88888888ffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 7, 7 => 0xffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00ffccffccffccffccccccccccccccccccfafafafafafafafa000000000000000022222222222222222222222222222222eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaa
  | 7, 8 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc50505050505050505050505050505050
  | 7, 9 => 0xfff0fff0ff00ff00fff0fff0ff00ff0055550000555500005555000055550000ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaa00aa00aa00aa00
  | 7, 10 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0
  | 7, 11 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 7, 12 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000f0f00000f0f000000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0eeeeeeeeeeeeeeeecccccccccccccccc
  | 7, 13 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x900c0d0290040240c0040050000900c0b02900002403020074010030080601540400c02004005
  | 5, 0, 0 => 0x900c230800e500022024030340e5000040842007c06500011024030200e501009030150041e600011024030401d50100304c020041c6000160240306c0e5000160240304c1a50000900c190600e5000110240304c0a5000110240305c0e5000160080c0540e5000140240304c07500011024030480e50001100c1003c0e5
  | 5, 0, 1 => 0x1009030200380160002b00c130543250000400c310900e5000040c00c0800e50002f094030b80e5000110242d0400e500011024030400e50001100c1303c1d500011024030b01d5000090ac030a80e5010290240c0380060001600c020800e50100900c0203805600004024280900e500004024270980e50940304c24038066
  | 5, 0, 2 => 0x900c100f40e500011024280800e50002b00c130181c5000220240302c0e50002b0f0130540e50100904c0c0041c6000110d013054065000110ec130543250003a00c13054325000030e4310800e5000380240304c0e500011024030980e5000040dc13054325000110d813054355000040d013054015000110cc030400e5
  | 5, 0, 3 => 0x242500c1303805600004024471180e500011024030b80e50000900c0d054455000110cc0304c1d5000090ac0304c1d5000160240c0800e500011024101100e5010030080600043600004108130543250000900c4107c405000110242d04c1d5000110240304c1d50003f0100909c2650000400c3e0540150000900c190900e5
  | 5, 0, 4 => 0x100900c130180560100900c13004006000040244f0b80e50002500c020900e5000040240304c0a50003f0440900c265000040244e1180e50000900c0b1344c50004b0440900c135000040240c1280e5000490d8130543550001100c310800e501003008150041e60003f0440900c10500004120130543550100300824038066
  | 5, 0, 5 => 0x1003008200380160000900c230541e500011024131101d50000900c530540750002500c131481c50000900c130f41d5000041442007c355000110cc2d04c0e500004140130543250102900c02038006
  | 6, 0, 0 => 0x110240304c5f0398001640304c5e07c406000040d03e0541f0198000100904c5d07c0e6000040a403008200398000103404c1507c0660003f0105c024030998000100916c2007c0e6000110245a04c150398000fc1100c130540f600059160130541f1018000440900c570540e6000040c00304c0e0718001583f0100900c2660000900c0b0801f1558001502500c2e07c0e6
  | 6, 0, 1 => 0x160240304c200398000246904c1507c32600004024280800e10d800170110240304c1d6000110240304c680398000240319c1507c406000030c42007c660398000bc2500c130800e6000110240304c65039800010300d0130540e60001102403190150398000100900c130900e60000900c6118c1f101800188160240304c0e60000900c6105460101800010131441507c356
  | 6, 0, 2 => 0x9160610541f1018000440900c200b00e60003f0100900c7107d800010220240304c0e600004024031c0200398001bc0900c610541f600011024030401f0398001b8040d8130541f60006d0440300815039800010310a02007c0e600009064280541f079800010090a0201b00e6000090e80304c150398000100304c151ac0e60006a00c0b0541f1558000c00304c151980e6
  | 6, 0, 3 => 0x2500c020807f0398000100900c131347e60003f0440900c130718000445900c130540e600011024031f415039800024031845e07c406000041f00304c151ed800010091e8790540e600004024031e01f0398000103b04c151dc326000040240304c760398000100900c750900e6000040241507c74039800010090a02007c0e6000040240304c201cd800010091c8201b00e6
  | 6, 0, 4 => 0x422c4204c150398000240302c8a07c556000040240304c1f0758000440900c132240e60000900c8804c150398000440900c1321c0e6000140440900c13039800024031841f2184060000400c3107c0e0018000100921413054356000040240304c841ed80020c0900c130f40e600009208130541f03980002403184151008160001100c130800f0398000240304c3d2000e6
  | 6, 0, 5 => 0x11024032501503980024c090302007c0e60000900c9207c40071800010090801f2440e600009160131781f101800010090a04d0800e6000040240304c9007180400c1300815038017000040d813054600d580001011024030400e60000900c8f0801f03980004403238130540e60008d02403034150398000fc0900c2607c666000091841507c44101825230020301507c0e7
  | 6, 0, 6 => 0x5c02403064200398000100900c9b0980e600004024201b09a039800024030541f2641e6000040d8130541f0c98000440900c132600e6000040242807c970398000100900c1303805600004024030082403980000c190801f03c0e6000960240304c150398000100900c6407c7e60000402403098600398000100900c131ec00600011024031841503980002403064202540e6
  | 6, 0, 7 => 0x900c0b07c400018000948c04ca207c0e600004024030b86c0398000100900c131280e60000900c130543d0398001a8a102c1507c0e6000040d013054a00198000100900c1527c0e60003f0100900c9e07d8000440900c9d0540e600009094030b87f0398000100900c2e0384360000900c610547f101800010032702007c0e6000830440904c4403980402403008200387b7
  | 6, 0, 8 => 0x402403030240398000103604c1f2183560000900c61054a91018000100900c2e07c0e60000400c3e0540610d8001700900c0b054556000110245804c150398002a00904c151100e60000400ca70801f019800010092981507c3260000402413054a503980000c0b0541f03c556000040a43404c150398000100c0806c03c0e6000a40940304c150398000100928c2007c0e6
  | 6, 0, 9 => 0x900c190546c0798000100304c1507caf600004024ae0806c0398000103b04c1518032600016024030542c039800010302b4130543560000400c310800e10d8000240306415078436000111f00304c150398000440900c131780e600004024ac030150398000100900c131481c600004024030b07b071800010ab04c1507c3260002500c13054aa0398000bc2500c150b00e6
  | 6, 0, 10 => 0x900c190541f079800010092d41507c3260001600c130540f039800010090981f1100e6000040ec9d0541f0c98000440900c132180e60000400c1303c7b0718000440900c13054326000110240304c84039800010032d02007c0e60000900c1507cb303980000c190c41507c1e600011024031d4150798002c82f0940304c0e60000400c310806c03980001009250b12c00e6
  | 6, 0, 11 => 0x40d8130547f0d58000103300c2e07c0e6000040240304cbb039800044030542c03c0e600004024ba0801f0d58000bc0304c152e40e60004900c3604c150398000103404c151800660003f20c110240304d80024c3b04ca207c0e6000b80240304c200398000440904c151100e6000040d813054352dd800010091e8132880e600011024b603015039800010030c42007c0e6
  | 6, 0, 12 => 0x900cbf0541f0398000fc040240309843600009064280801f0398000103404c152f8066000040ec1307c860c98000100900c261fc0e6000090ac0304c8603982500c1307c400181c70000900c610801f101800010bd00c13054016000091240304c150398000440900c13038006000040240304c010718000246904cbc07c356000092840b0541f1558000240302c1f1541c6
  | 6, 0, 13 => 0x1029024130300e071c000580900c130381c6000c50240304c150398000440900c133100e60000900c13054c3039800088110240304c0e600009030201b0660398000440900c0d0800e60002f0940304c0e0718000242b04c151100e60003f0100900c261b1800010c200c0207c0e6000040240302c24039800010030c44d0800e6000040240c080c103980001009300130541f6
  | 6, 0, 14 => 0x4024cb0801f03980001003008153284360000900c1907c0e00180400c020540607843700011024030b00e0718000240304c230540e60003f0440900c130558000940304c153240e6000c80240304c150398000440900cc70540e6000040d01307c86019800010c600c130543260003f0100900c2607d800010030c41f25c0e60000404c210541f019800010090a0201800e6
  | 6, 0, 15 => 0x4024d404cb10398040240300820038d3700004348130541f0198000440304c0f0381c6000110240304c1f075800024033441507c406000040240304c4d1318000100900c1f3400e60000400ccf0801f039800010090842007c0e6000040ec130547f0c98003380900c130541f60001100c13054cd039800010093301507c0e6000000440900c100394000240304c661ec1c6
  | 6, 1, 0 => 0x40d8130801f0d5800024032481507c406000040d8132f01f0d58003680900c0b1340e6000040240c36420039800044090f0130540e60000900c0b0801f131800010031442007c0e6000040240336015079800010090306c0380060000900c13054d703980020c11024030400e6000d60240304c1501d8003540900c1307c7e6000040241309044039800024030646507c1e6
  | 6, 1, 1 => 0x40a4030f8150398000440900c133800e60000404c1507cdf0d58000440900c132f00e60100900c0c0800e34dc00044bd00c13054066000110240304c0e075800024de04c1f1001c60003f0100900cdd07d8000100900c1301c1c60000400c3e054a0019800024030801f2640e6000110240304c153718000103404c151fc0660003f0242b00c1305580036c0900c130540e6
  | 6, 1, 2 => 0x40240315c4d0398000100911c203a40e60100900c130180010dc000100911ce03a40e6000da0240304ce80398000240302c1f154e76000040240c080e60398003940900c0b0541f6000040a40903020039800390090ac0304c0e6000040440900c130758000580304c020540e60000900c19054e3079800010092d4153880e6000110240304c200398000100911ce10540e6
  | 6, 1, 3 => 0x43bc0900c2e03980000c190c42007c0e600011024031d420039800010090a0201fc0e60000900c190806c03982500c130807f038067000ee0103b04c1507d8000940304ca21fc0e60001102403040150398000fc040240304c246000110240304ced039800010ec0801f03c0e60000900c190800e10d8000100900c2e1800e600011024033ac1303980000c130541f3a80e6
  | 6, 1, 4 => 0x400c310806003980002403064151801e600004024031041f03980001009030f31b00e6000040cc031901f0398000100304cf207c0e60000900c190801f03980000c610541f03c40600004024033c4151ed800010c60f0130540e6000040ec130801f0c98000242b00c130800e6000252309d0541f03980400c0207c0e018007000111a80304c150398003c00900c130540e6
  | 6, 1, 5 => 0x904c151103d0398003e80304cf907c066000830440900c2c0398003e0110240304c0e6000f70100900c130718000440900c1325c0e6000040240304cf61ed8000240302c151b055600004024f504c150398000fc04024280801f60000900c132183d039800010c600c130181c60000900cf40541f0798001640304c1f1001c60005c02403184151018000240302c15154436
  | 6, 1, 6 => 0x40240c080fd039800010090b81f1100e6000040247a274150398000440900c132280e6000040c0130301503980020c1100c1303c0e600025230130541f0c98040240304c24038067000041700900c100398000240302c1507c556000040ec1307c323f180001009030201b00e6000040247a04c980398003e80304c1f0181c6000040d0130801f0198000100900c133ec0e6
  | 6, 1, 7 => 0x900c6107c400718000100900c131ec1c6000040240307d020398000100900c130550160002f0940304c150398040a403008150381e70100904c0c0540e005c000100900c133e47b60000402403400153718003e83404c1507c066000091a41307c350718040240304c150041e7000930ec9d0541f0398000440900c020800e60000900c1913420039800024ff04cfe07c7e6
  | 6, 1, 8 => 0x3f2580900c130558000103000c132180e6000040c00304c150c98000107c1e8130540e60003f0100900c261818000106a030151b00e6000160240304c150398000440904c861100e60000900c1305506039800010034141507c0e60010400c130541f0398000440900c130545560000900c1907c97039800024030641f2181e6000110240304c1540d800010360541f0b0356
  | 6, 1, 9 => 0x930ec130541f0c9800010090302041c0e6000040244704c890398000100900c13054736000041703604c150d5800010091e813054326000040243404c151ed8000440900c0c0800e600004024030b87f0398000103004c151100e600011024030542c0398000fc040240326c2660002b00c130540e01980400c020800e018437000040c42007c44039800024190541f1101e6
  | 6, 1, 10 => 0x11024ff04c150398000100900cd80800e6000040240304d0910d80000c3904c310540e6010090302007c0e0c9c000245804c1f1001c600108024030641507d8000105c024030980e600011024033c4150398000440304c1503c0e60000900c1907c1e00180015804024030980e6000b20440900c13039800010030981f03c0e60003f0240304c150f5800010090306c25c0e6
  | 6, 1, 11 => 0x404c1507d0d0c98000110c0d813054356000040ec1507c2c0c98000242b00c150b00e6000040240c080770398000100900c1342d0a6000110244704c150398000242500c130900e6000300e80304c150398000440900c131001c60000900c3904c15039800010090308a1b00e6000110240304cf6039800010030c4201fc0e60000900c190547f0798000fc04024030b81f6
  | 6, 1, 12 => 0x3f0440904c151118000ac0304c1503c0e6000110251200c130398000fc0400c310801f600004025110801f0398000100900c134400e6000040240c0546c1558000fc040242607c446000040d81307c35071800024030642038c0e6000110240304d0f0398040a40900c130380070003f0440900c13219800024034382007c0e6000000440900c130754000440900c1301c1c6
  | 6, 1, 13 => 0x4024034581f039800010030c4152541e600011024a104c150398000440900c130381c6000110240302c200398000111504c1507c356000040d01507c2c0198000240304c200f40e6000110240304cf90398000440900c134500e6000092301307d130718000105c0ec130543260003f0103000c1305580020c110240304c1d600004024031c41f0398000440900c130547e6
  | 6, 1, 14 => 0x110240304d1f071800044090d0130540e600009478b50541f0398000100900d1d1180e6000110251c04c150398000100900d1b0541f6000041703404c150198000fc04024030987f6000040240304c1f46980400c130080607043700004024030902c03980001009138132240e60003604c1507c660d5800464040240304c7b6001180440304d170398000440900c5f0b00e6
  | 6, 1, 15 => 0x110240304c150758000440904c280540e60000900c190801f0798000103b04c1f0c81c6000040245a04d0b0398000242b00c130381c60002500c9d0547f0398000440900c790540e600004024130541f49180048c09488130540e6000040ec130543248580004409480130540e60000900cf40801f0398000100304c2403c0e60000900c1908060039800024030981f1980e6
  | 6, 2, 0 => 0x110252804c150398000100900c9e07c0e60000900c610544010d8001a43604c1507c356000040a02007c0f0398003e8030f81507c0660005c0440900c100398000100949c130540e6000b80240304c150398000100900c134980e60000900c0b05460155800010090a0202540e60000900c1507d251018000103000c130800e60002f0940304c890398000440904c201100e6
  | 6, 2, 1 => 0x404c1507d2d03980001009250b11b00e60002500c130547f0c98000112c04c1507c0660000402447400150398000ec130541f1983260000900c610546c1018000103404c1f0181c60000400c2007d2b0398000240304d2a07c0e60100900c130800e005c000105c024280800e6000040240c4506c0398000100900c134a41c600004024ec0801f0398000103404cf907c066
  | 6, 2, 2 => 0x1320440900c130398000240302c1f218556000040240c4c4200398000100900c1507d3060003404c1507c66019800464110240304c0e60000900c0b0552f1558000105c0240304c1d6000110240340020039800024190801f1100e600004024030f8151ed8000940304c1f4b81c6000091a4a60541f0d5800024031841507c406000040a402030150398000440900c131ec1c6
  | 6, 2, 3 => 0x40240c45107039800010090302007c326000830440900c130398000240b0541f1105560000900c1309066039804024030080e0004370000900c150b03d0398000440900c132000e6000094d80304c1f1018000100900c134d40e60000900d340801f101800010094cc130547b6000160241303015039800010310a01507c1e600004024030401f0398000fc110240304c206
  | 6, 2, 4 => 0x40d8130546c0d58002a00900c130540e6000160240304c860398000440900c134e80e60008b0ac0304c150398004e42500c130540e6000040d8130543510d8000bc2500c132180e60000304c1503c3d0398000ccff04cfe07c0e60000900c190807f0398000240302c151553860100900c021b00e001c000440900c13054456000110240304d3703980020c110242d04c0e6
  | 6, 2, 5 => 0x3f024030642007d80001009030d90540e60001602413054440398000100903020038b760000400c2e07c0f0398000113f0ec1305432600011024ad04c150d58000240302c1507c4c60013e0100900d3d07d8000100900c26038436000040253c03015039800024280801f1980e600004024131107b0718000240304c1507d3b60000402527190150398000bc2504c151100e6
  | 6, 2, 6 => 0x40247a04c1540d8000cc0304cfe07c7e6000040240350c2e0398000440304c310540e6000040d01305542019800044030d8130540e60000400c1507d410398000240323c1507c1e6000110240304ca20398000103604c1507c356000041700900c2e0398000100900c261b00e60000422c3704c150398000440900c860b00e60000900c0b0547f1558000440900c13039406
  | 6, 2, 7 => 0x110240304c154298000440304c8603c0e6000040252840015039800010030c4202540e6001470240304c1503980002403064152541e6000040c0030542c039800010092d4151b00e6000f80fc110240304d800024130541f5180e6000040d8a60541f0d58000114504c1507c0e60102900c130080e071c00044090542c1100e6000830443300c130398000440304d440540e6
  | 6, 2, 8 => 0x1102403298150398000105c00c310800e6000040247a030200398001700900c190541e6000293e80304c150398000240315cfe07c7e60001104c151100f0398000440900c3e0540e6000110242d04c1503980000c190541f03c1e60003f01009030201b1800010130541f5240660002500c130540e1498000440900d480800e6000110240304c150398000100900c2607c0e6
  | 6, 2, 9 => 0x5900c610541f1018000fc2f0940304c15600009478130541f0c98040a409030150381e7000040ec130546c0c980020c0900c135380e6000110253304c15039800024030541f53455600009478135301f0398000103b04ca207c326000040ec130543210d800010090a01f0380060014b00c1307c400718000943c04c151fc0e600004024280814a0398000240304c3d0381c6
  | 6, 2, 10 => 0x40d0130540610d8000443300c130540e6000040245b0800e10d80001003548310800e6000110240314c15039800010030c415078436000040ec130541f0c98000440900c130400e6000090ac0304c1503980400c020807f0380670003f0580900c1305580022c110ec130540e6001510103404c1507d8000115000c130541f60002500d4f04c150398000fc040240307d026
  | 6, 2, 11 => 0xfc0400c2607c0f60000900c2e07c660398000440904c440381c6000040d813055570d58000940304d560540e60000400c1305555039800024030641f0781c6000040d0130546c0198000100900d541180e60003f0440900c150b18000100900cdd07c0e600004024f504c200398000440954c132c40e6
  | 7, 0, 0 => 0x4024131b0861100e700004570130541f56c0e70000452c0304c1507c0e7000040440900c132180e70015a3540900c1307c0e700004024031d41f25c0e700004024031d41f2181e7000040240304c86038817000040240304c151b055700004024031902007c0e7001591640304c1507c40700004024030082007c0e70005c0440304c1503c0e7000930240304c1507c0e70000400c150b00f5600e70000420c5c0240304c0e7
  | 7, 0, 1 => 0x40241303015038b77000040240304c1f21832700004024035801f0b00e7000040240304c150395f700004024ad0541f0b03570000904c2007c441980e700004024130552f1100e7000045780900c1342c0e7000000103404c1507c066000540440900c130540e7000110240304c151fc0e7000040240302c1f038007000040240304c1f5741c700004024030981507c0e70000904c280541f1980e700004024131781f1100e7
  | 7, 0, 2 => 0x900c130547f58c0e700004024032881f0b00e7000040240304c1507d0370000402403274151fc0e7000040440904c151100e70000402403588130540e700004024030302003843700004024750541f1101e700004024130544403881700009094030547f0b00e700004024030542c038437000040240307c2c03940700004024030641507c1e70003f0240304c190541f70000900c6904c1f0381c7000045840900c130540e7
  | 7, 0, 3 => 0x400c130556c03c0e70000400c360541f0b00e700004024030546c0b00e700004024035ac2007c0e70016a0240304c1507c0e700004024130541f110327000040240304d691fc0e70000900c13055681980e70000900d6704c151980e70003f0100900c940541f700004024b60301f2180e70000402403250152c00e7000040240304c1507c557000040241307c841100e7000045980304c155940e7000040240304c1f5900e7
  | 7, 0, 4 => 0x42c80900c13038437000042b4130541f03c357000045c40900c130540e7000040240304d420381c700011024031e8130540e70000900c13055701980e70016f0240302c8a07c0e70016e0fc040240304c1570003f0100900c610541f7000040bc0900c132240e70016d0248c04c1507c0e70000402403184152a40e70000402403030201b00e7000041b4030082007c0e70000400c310541f0b00e7000040241307c861100e7
  | 7, 0, 5 => 0x17a0100900c1307c0e70000400c1307c0f0394070000900c13055791980e70000402403008ed07c0e7000f80fc040240307c2c7001780248c04c2007c0e700004024035dc1507c0e70000900c135d9751980e7000045d00900c130540e7000042f40304c15280067000040240c0546c0381e70000402403551000540e7000000100900c130900e600004024035cc130540e7000b20242500c131fc0e7000040240304c155c80e7
  | 7, 0, 6 => 0x3f0440900c130541f7000040240304d8007c0e70000422c091e8130540e7000042c80900c131b00e7000040240304c155fc0e700004170092b413054357000540940304c155f40e70003f0100900c130546070000400c130557e03c0e70000900c130557d1980e70002500c130547f03c0e70000400c130540f03843700004024130557c1b00e70000400c130c4152540e70000400c1f2182c03c0e7000040240304c155ec0e7
  | 7, 0, 7 => 0x41700900c860b00e70001102403520130540e7000041700900c1303940700004024030541f0b00e700004024031d41f07800700004610091e8130540e70000402403054fd0b00e7000040245804c151fc0e7000040240304c1560c0e7000040240304c202800e7000040240304c200387b70000400c130541f6080e700004024031802c0381c70000400c132881f03c0e7000040240304c156040e7000040a40900c130381c7
  | 7, 0, 8 => 0x40541f0b04403c0e7000040240304c86038b77000041700900c132880e7000040253f00c130381c7000040c00304c15038357001080100900c750541f7000110240304c155380e7000040a4bd00c130540e7000045980900c132180e700004024ff04c150384370003f0100904c0c0546c70008b24c3b04c1507c0e700004024030302007c0e7000046146a00c130540e7000041640304c2007c0e70000400c130546c03c0e7
  | 7, 0, 9 => 0x18a0440900c130540e7000040240304d890381c70000900c130807f1980e7000041700304c310540e7000040247a04c0c0540e7000f80fc0400c1307c0f700004024ff04c151b00e700004024030084d0800e700004170030d8130540e70000402403055880b00e70100900c020301f0381c800004024030541f61c0e7000040240304c5e1fc0e70003f010ef0240304c157000040240304c156180e70003f0100900c9d0541f7
  | 7, 0, 10 => 0x40240304c40070437000045980904c151100e700159024031841507c407000f81583f0100900c137000043080900c1307c0e7000041b403008ed07c0e700004024030558e0b00e700004170090542c1100e7000042c80900c1307c0e7000040258d04cb107c0e700004024130a0155280e70000400c130540f6300e70016f0240302c1507c557000041700304d440540e7000f80100900c1307c1c7000040240362c1507c0e7
  | 7, 0, 11 => 0x3f0100900c13055587000040240304c7f2100e7000040244704c15038437000040241307c44038007000040247a04c15038357000041700900c130550a7000041700304c8603c0e70000400d480801f03c0e700004024033c41507c0e70000400c130541f03c0e7000040241305444038b770000400c13054fd03c0e7000f80fc041700900c1370000900c130547f2e40e700004024031d4151fc1e70000400c131800f0381c7
  | 7, 0, 12 => 0x4025910541f6400e7000041700900c130540e70000900c0b0801f0384070005c0440900c130381c70003f0100900d3d0801f70002f0440900c130540e7000040240304c7f2180e7000093e80304c152800e70000400c3e0541f03c0e7000040240304c151fc327000040240363c1f0394070000900c13055421980e7001590240304c15180407000560100900c130540e7000040240304c6c1001c700000010090a02007c0e6
  | 7, 0, 13 => 0x40240304c156580e7000040240304c1503995700004024030801f6500e7001190240304c1f1980e7000040a4030ec130540e70003f0100900c13218437000040244704c151b00e70003f01009160130541f7000040247a04c152c40e70003f0100900c2607c0e70003f0100900c130559370019200c130541f1980e700004024030081f25c0e700004024ff04c1507c0e7000040245804c152a40e7000041700900d480800e7
  | 7, 0, 14 => 0x40240304c5e2a40e700004024b6030151fc0e70003f0440900c130540e7000040240304c1f4b81c70000900c151802c1980e70000400c136681f6640e7000290240304c151980e7000040243c04c151800e70000400c130558e03c0e700004170130544403c0e7000041700900c3e0540e7000110240304c155940e70000402403055980b00e700004024130541f5240e700004024030541f65c0e70000400ca60541f03c0e7
  | 7, 0, 15 => 0x422c3b0541f0b00e700004024032999e07c0e70000900c130642007c0e7000110240304c153a40e700004024ff04c156740e7000040240304c1f1001c7000094fc0304c151980e70003f0240304c2007c6670003f0100900c130552f7000041700900ca60540e7000046700304c1507c0670019b0240304c1507c0e700004024130547f1100e7000040240304d1f6241c70003f0100900c131781f70003f0100900c131b0867
  | 7, 1, 0 => 0x40244704c1507c0e7000930240304c151dc0e700004024030801f6900e7000040240368c130540e700004024031e8132180e70000422c130541f4340e70100900c1305406078438000040240317c1f6880e700004024030801f6840e7000d50240304c151fc0e70000400c1303d580381c70000417003055a00b00e7000040240367c1507c0e7000041a8030301507c0e7000040240304c151f84370003f0100904c15110437
  | 7, 1, 1 => 0x242500c8c04c2007c0e800004024032502007c0e7000040240304c151b07e70003f0100904c151b044700004024030304d0800e7000040240307c2c039a770003f010110240304c157000040240304c156980e70100304c020547f0380680000400c151fc2c03c0e70000402403134150b00e70000900c13055891980e70000402403055070b00e7000040240304c1507da570003f0100900c13054817000040240304c15328437
  | 7, 1, 2 => 0x4024031842007c0e7000042f40304c15180067000040240304ca92180e70006f5640900c130541f7000040cc030541f0b00e7000040241316c1503843700004024ad04c1f0d41c70000304c151800f1980e7000040240304cf90384370016f00c0b0541f03c0e70003f0100900c1307c8470000400d5204c310540e70000400c130559803c0e7000040240304d14038437000040240363c1507c0e70000402413055a81100e7
  | 7, 1, 3 => 0x1590245804c1507c407000090940304c7f0381c700004025ac04c1507c0e700004024a104c15038437000040240304c0e070437000040247a04c151100e70000402403275ab07c0e7000040240302c20038437000040240304c7f6a80e700004170094cc130540e700004430030d8130540e7001a90100900c130541f70003f0100900c1307c867000040240304cb02180e70102500c1307c0e0181c800004025532c41f0b00e7
  | 7, 1, 4 => 0x4024030c42007c0e7000040240317c2c038437000040240304c201800e7000040240304c7f038007000040240304db207c1c7000046c40900c130540e70000402413055b01100e7000046bc0304c1507c0e7000040240304ce01800e7001ae0240304c1f1001c7000040240304cf91b00e700004024ff04c156600e70016f1700900c0b0540e7000040240304cbc1800e700004024036b42007c0e7000040240304d141b00e7
  | 7, 1, 5 => 0x400c131341503c0e70000402413054a91100e700004025b504c1507c0e7000040240304c241fc0e7000042c83300c1307c0e70000400c130550703c0e700004024a104c151b00e70000400c3604c1f0381c7000040240304c6c0381c7000110240304c2007c0e7000040240302c201b00e70003f010092d80c0541f7001b40240304c1507c0e7001b30240304c1507c407010030081507c0e0181e8000044600304d17038437
  | 7, 1, 6 => 0x402413030201b00e70000402413055b81100e7000040241f0b0440381c7000046dc030081507c0e700004094032741507c0e70000422c5c0ec130540e7000040240304c15039b6700004024030301f25c0e7000040240304c1507c7e70003f0100904c1507c4470000402403548130540e70000400c020541f038ca70000402413054b01100e70000400c130c41f0381c7001590240304c5e07c407000040240329c1507c1e7
  | 7, 1, 7 => 0x4024032742007c0e700004024036fc2007c0e70000400dbe0081507c0e70000400dbd0541f6f00e70015a024033f81f0b00e700004025bb04c1507c0e7000040240304c15038907000040250c00c130540e700004024036e8150b00e70000900c1302c1507c5570000454c132c41f03c0e7000040c00900c130540e7000044600304d171b00e7000040240304c240540e7000040240317c6c0b00e7000040240304c1f039b97
  | 7, 1, 8 => 0x560fc04024030542c7000041700954c132c40e7000040ccff04c1507c0e70000304c1503d581980e7000041703300c130540e7001c50100900c130540e70000402403055c40b00e7001c30240304c155940e70000402403055c20b00e7000040241316c1507c0e700004024037041507c0e70003f010030541f0b00f7000043bc0900c130800e7001590240304c151008170003f0100900c137001f70000900c750642007c0e7
  | 7, 1, 9 => 0x3f0105c024030542c700004025cb00c130540e7001590240304c1f218407000040240304d1f070437000040240304dca0540e7000040bc0900c132180e7001c90240304c151fc0e7000040243404c1503843700004024a104c1507c0e700004024030f8f907c0e7000040240302c2007c0e70000402403720130540e7000040240304cfd0381c70000402403054e971c0e7000040a40304c020540e7000097180304c151fc0e7
  | 7, 1, 10 => 0x44e40900c130540e7000040240317c1f0b00e7000093e80304c151800e70003f0100900c13054b770000404c1f1100f0381c700004024030f81f0381c7000092b4130541f198357000040240304dd10800e7001d00240304c7f2180e70003f011660240304c1570000402403054770b00e7000040240304c7f039cf70000400d1504c1507c0e7001ce0100900c130540e7001cd0100900d3d0541f70005c7300900c130540e7
  | 7, 1, 11 => 0x900c1307c660394070015a00c133f81f03c0e7000040240304ced1800e7000040243c04c1507c3270000400c136e81503c0e70000402403055570b00e7000040248c0302007c0e7000040240304d1f1b01c700004025d400c130540e70003f0100900c1307c007000040240304c15039d37000040240304dd207c0e7000040243404c151b00e7000040240304c205600e7000040240304c865940e7000040243c04d4c07c0e7
  | 7, 1, 12 => 0x159024130541f110407000040240304d8e0381c7000041700904c440381c7000040240304c2064c0e7000110240304c156800e7000040bc0904c151100e700004024032981f0381c7000040240375c1507c0e7000540940304c150384370000400c570541f03c0e70003f0100900c13055d670000900c13054660384370000900c1f2182c1980e7000040243c04c1f2180e7000040240304c1f7540e700004024030308a07c0e7
  | 7, 1, 13 => 0x15a024ff04cfe07c0e700004024031941f0b00e70015a1700900c133f80e7000047680304c1507c0e7000560fc0400c130540f7000040cc0304cb107c0e7000290580900c130540e7001d0024130547f1100e7000040240304c156607e70000400dd904c1507c0670000900d1e04c1507c0e7000040240304c1f7600e700004024d400c130540e700004024031d4201800e70000900c132881f1980e7000040245804c2007c0e7
  | 7, 1, 14 => 0x400c130547703c0e70000417009168130540e70003f0105c00c130540f7000041a80304c151800e70000304c310541f1980e70000402413054445940e70003f011df0240304c157000047780900c130540e700004024ff15c1507c0e7000540940304c151b00e700004024030541f7740e7000040240304c157700e7000041700900c570540e7000560100900c13055db7000030d8130541f1980e70000900c130546c1980e7
  | 7, 1, 15 => 0x478c0900c130540e7000f80fc0900c1307c667000040240304d757880e7000040240304d7c2180e7000040240304c157840e70003f0100900c130547f7000040243404c1507c0e7000040240304c204bc0e70000400c1317c1f03c0e700004024130a015038437000040240304d310800e7000090541f0b0441980e7000000240304c150f40e6000ee0100900c130541f700004024280542007c0e700004025e004c1507c0e7
  | 7, 2, 0 => 0x40940304c1507c327000040240304c20038817000040240304d980381c700004024340f81507c0e7000042f40304c1f21806700004025e804c6c2180e70000479c0900c130540e70000304c1f2180f1980e70000402403798130540e700004024031fc2c0381c700004024033441507c0e70000400c130555703c0e700004024030541f7940e7000040240304de42180e7000040240304c652540e7000040241308044038437
  | 7, 2, 1 => 0x900c130541f1980e7000110240304c1545c0e70000400c640541f03c0e700004024130806c1100e70000900c13054fd1980e7000040240304c1507dea7000040440900c130800e70000404c310a01507c0e70000900c13180660381c7000040ec130541f018357000040240304c1f7a40e70016f024a102c1507c0e7000041700900c1317c0e70016f0240302c1f0381c700004024130a0151b00e700004024031d42007c1e7
  | 7, 2, 2 => 0x402413055e41100e7000c60242b00c130540e7000040240315cb107c0e7000040240304d1441c0e7000110240304c150f40e700004024130557c1100e7000040240304c2007c3270003f011ec0240304c1f7001590440900c130540e70005c0240304c861980e7000540940304c1507c0e7000040cc0304c1507c7e70000400c131941f03c0e70000900d480801f1980e700004024130541f7ac35700004024030301507c557
  | 7, 2, 3 => 0x4024131c8151b00e70003f0100900c7a04c157001780248c0541f0b00e7000040240304c6025c0e700004024031e41507c0e7000040240304c157b40e7000041700900c131940e7000110240304c150b00e7000042f4130541f110067000000100900c2e07c0e6000041700900c640540e7000041700304da00381c7000130541f1100f1980e70000900c3e0541f1980e70000422c3b04c1f0381c7000040240304c700540e7
  | 7, 2, 4 => 0x900c130541f7b80e7000043180900c132180e700004024b60302007c0e700004024133801f1100e700004024130a01507c0e70000900c1302c1f1001c7000f80100900c131800e70000900c130558e1980e70005c02413054441980e700004024132f01f1100e70000400c13055a05940e70000900ca60541f1980e7000041700900c131a00e70000400c131fc0f0381c7000040240302c4d0800e7000040240304d070381c7
  | 7, 2, 5 => 0x40240304c157cc0e7001590240304c151fc407000040244e04c1507c0e70003f0100900c13054b07000040240304c157c80e70003f0100900c13054a97000040240304c157c40e700004024037c0130540e7000047bc0900c130540e700004024130801f1100e70000402403054a00b00e7000040cc0304c1f0381c7000040240304c15038527000046280900d000540e700004024030542c0387b700004024032481507c0e7
  | 7, 2, 6 => 0x178230130541f03c0e70000400c130540f7e40e7000043180904c151100e7000040240c0801f1b00e70000400c2007c2c03c0e7000040240304c157e07b700004025f70546c0b00e7000092b46904c1507c35700004024037d8130540e7000040240315c1507c7e70002500c13008151fc0e70003f0100900c1f0b01c70015a0240304cfe07c7e7000047d4030081507c0e7000040240304c157d00e700004164030541f0b00e7
  | 7, 2, 7 => 0x400c130540f0387b7000040240304dfb07c0e70000900c13055981980e7000000440900c132180e60000900c6904c15038437000093e80304c1f2180e70003f0100900dfa04c1f70100900c1307c0e018008000041a80304c154bc0e7000040240359c130540e7000040240302c1f25c0e7000110240304c155d40e7000041b45c00c020540e70000900c151fc2c1980e7000040243c04c151fc0e700004024de04c1f0381c7
  | 7, 2, 8 => 0x40240304c20038d37000040240304c20038b77000040240304c157f40e7000031a43604c1507c0e70000900c6904c151b00e700004024030801f7f00e7000040240304c1f0c8fc7000040252804c1507c0e70017817009230130540e7000045980900c130800e70000400c13054a003c0e700004024034f0130540e7001190100900c1307c407000040240304c8a1800e7000040240304c155c00e7000041700900c200b00e7
  | 7, 2, 9 => 0x402403008201800e700004024038081507c0e70005c00c13055a01980e70008b0ec130541f1980e700004024038042007c0e7000930240304c151800e700004024130541f8000e70003f0100304c1f03c1c700004024030541f7fc0e7000040240307c870b00e7000040240304c155e40e700000010030c42007c0e600000024030641507c1e6000047f80900c130540e7000040240304cd90540e7000040240315c1f0381c7
  | 7, 2, 10 => 0x3f0102f0240304c157001590240304c152a44070000304c151fc0f1980e70000900c13134151980e70000900c13055071980e70008d0440900c130540e700004024133b41f1100e7000041705900c130540e7000560fc040240304c1c7000041700900c7d0540e7000041a80304c1f2180e7000000440904c151100e600083170110240304c0e7002030240304c1507c0e7000093e8130541f1100e700004024032241f0b00e7
  | 7, 2, 11 => 0x3300c130541f1980e7001190100900c1303843700004024130541f81c0e700004024750801f1100e70000900c130541f8180e70003f7400900c130547f7000040240353c130540e70008b0940304c151fc0e7000040240304c770381c7000160240304c151b00e7000042f40304c151fc067000040260504c1507c0e700004024030642007c0e7000048100900c130800e7000000103000c130540e60003f0105c0240304c1c7
  | 7, 2, 12 => 0x20b00c130547f03c0e7000041a8130541f1100e70000900c6904c1507c0e7000040240304d570381c7000040240304ce01fc0e70020a0100900c130540e70000900c1323c1507c0e70003f0100900c13055657000040240304cbc1fc0e7000040240302c8a07c0e700093024032741507c0e70000954c132c41f1980e7000040240304ce80800e7000040240304c158240e7000041700304c2003c0e7000040240304c158200e7
  | 7, 2, 13 => 0x3f0100900c1308043700004024130541f2440e70000400c132241f03c0e7000040240304c15180557000090940304c1564c0e7000040240304c158380e7000040240c0541f03a0d7000040240304c1f1ec1c7001190100900c131b00e70000900c190541f0b00e70000400c1307c8703c0e7000040240304c201fc0e70002f0940304c1507c0e70003f024030541f0b06670003f010090f0130541f7000048300304c1507c0e7
  | 7, 2, 14 => 0x900c13064152540e70000900c692981507c0e7000040240304c150380170021200c130541f58c0e70000900c0b0541f038557000160240304c1507c0e700093024130301507c0e7000041700900c1321c0e70013e0fc040240304c1f7000110240304d760540e7002110fc040240304c1570000402413180861100e70000402413134201100e700004024031901f0381c700004024038401507c0e7000040260f00c1307c0e7
  | 7, 2, 15 => 0x3f00c130541f03c667000048580304c1507c0e7000046480304c1507c0e70000900c570541f1980e70003f0100900c13055e47002150100900c130540e70003f0100900c130557c7000040240304c1503a147000040240304e1307c0e70000900c136e8151980e7000040240304c155080e700004460031911707c0e70003f0100900c130806c70000904c1f110660381c700004024034002007c0e7000041700900c132240e7
  | 7, 3, 0 => 0x110242500c130540e700004024038681507c0e7000560fc0900c130546670000402403054600b00e7000040a40900c130540e7000040240302c1507c55700004024132247f1100e7000040240304c8a4bc0e70000417003238130540e7000090940304c15038817000040240304c158644370003f010097a0130546c700004024031e8130800e70000304c190541f03c0e700004024130544403a1870000485c0304c1507c0e7
  | 7, 3, 1 => 0x900c13054771980e7000041b4030081f0381c70003f0100900c133801f7000093e80304c151fc0e70003f1700900c1305466700004024038702007c0e70003f0100900c132f01f700011024030541f0b00e700004024130546c2680e7000040240304d560540e70000402403030201800e70015e0440900c130540e7000040241307c971100e70020b00c130541f86c0e70940304c1507c0e10006800004024036f42007c0e7
  | 7, 3, 2 => 0x40240c0546c0b00e7000040261f00c130540e70000400c9c04c1507c0e7000040240304ced1fc0e7000040253f00c130540e70100900c13008150387b80003f0100900c130801f7000040240304c202c00e7000040240304c208780e7000f80100904c1f1100e7000040240304c202a40e70000400c940541f03c0e700004025e81e8130540e70000900c6904c158740e700004025910801f1100e70005c0240304c190540e7
  | 7, 3, 3 => 0x422c090302007c0e7000043bc0900c150b00e7000041700900c940540e7000042c80900c131800e7000040240304cf92800e700004024031d4201fc0e7001780248c04c1f0381c7000047f83300c130540e70000900c13055571980e70000400c1345c1f8880e70000400c610541f03c0e700004024030b81507c0e700004884030082007c0e7002200240304c1507c0e70015a0440900c130540e70000900c1317c1f1980e7
  | 7, 3, 4 => 0x930240304c1507c3270000420c0900c1307c0e70000900c640541f1980e70000400c130546003c0e7000040240304ca00381c7010290240304c150381e8000040240304e272180e7000041a80304c151fc0e7000041700900c610540e7000040240304c0e1ec1c70003f010c60240304c15700004024030311407c0e7000048980304c1507c0e700004024038942007c0e7002241700900c130540e7000040262304c1507c0e7
  | 7, 3, 5 => 0x4024030542c5600e700004024ff04c151800e7000000fc04024030981f6000042c8ef0240304c0e700004024132281f1100e70000404c0c0546c03c0e700004024038a81f0381c7000040240304c154bc557000041700900c132600e7000040240304c158a40e7000041640304c1f0381c70001100c130541f03c0e7000930240304c1f2180e7000040241328c1507c0e7002280940304c1507c0e70000900c131941f1980e7
  | 7, 3, 6 => 0x4024130a06507c0e70000402403055930b00e700093024130541f1100e70003f024fa00c130541f7000110240304c152180e7000043bc0304c1503c0e70000400c9d0541f03c0e70102500c130540e0184380000400c1329c1507c0670000402413056271100e70000900c131fc660381c7000040262c0301507c0e700004024ad04c150d44370005c0440900c130540e7000040bc2500c130540e7000040240304e2b0540e7
  | 7, 3, 7 => 0x40243c04c153880e7000040240c0801f0383570003f0100900c133b41f7001590240304c2007c407000042f43c04c1507c067000040bc0900c130800e700178024130541f8c00e7000040240304c1f8bc0e700004024032182c03843700004024020801f1100e70003f0100900c138b8157000040240304c0e10d4070000402403250b107c0e700004024580541f0b00e7000040262d04c1507c0e7000000fc110240304c156
  | 7, 3, 8 => 0x40240304df82104370003f0100900c750801f7000040240304c1f2185570006d00c020541f1980e7000930240304c158c80e7000040240304c601001c7000041700900c9d0540e7000040240304e3107c0e7000040240304c1f44c1c7001d00240304c201fc0e70100900c130800e018438000040240304ca2038437000040943c04c1507c0e7000040580900c130540e7000042b43604c1507c35700004024ad04c151b0357
  | 7, 3, 9 => 0x40244704c151800e70000900c2007c2c1980e700004024030552f0b00e7000040240304df8218437000040243c04c2007c0e70000400c130c415038437000040243404c152800e7000040240304c158d00e7000040240304c7f25c0e7000048cc0304c1507c0e700004024031781f0b00e70000400c3604c1503843700004024031b0860b00e7000040240304c205940e70000400c310542007c0e7000040240304c6c039407
  | 7, 3, 10 => 0x400c130559303c0e700004024030542c0388170000400c130c4151b00e7000f80fc040240304c437000110240304c157e00e70003f012370240304c1570000400c3604c151b00e700004024038d81f0b00e700004024038d42007c0e700004024ae04c151b00e70000422d3f0ec130540e700004024150b044038437000f80100900c131fc0e70003f0106a00c130541f7000040240304ca21b00e70000400c130540f5600e7
  | 7, 3, 11 => 0x5900c130541f1980e7000040240307c840b00e70000400c132d01507c0e7000040240304d6007c0e700004024151b02c1100e700004024ad04c1507c3570000900c13054a01980e70003f0100900c131808670003f0100900c13134207000040440900c150b00e70000400c132180f038437000040240304c208e00e70000900c13054660387b700004024130541f11055700004160130541f03c0e700004171c600c130540e7
  | 7, 3, 12 => 0x400c131b08603c0e7000040240329c2007c0e70000900c130641f0381c7000040240352020038437000090940304c151fc0e70000417009160130540e7000040240307c860b00e700004024038e8130540e700011024ad00c130540e70003f0240304c1f1981c7000040240304c1f039407000040240304c1f8e41c700004024030541f0b0327000f80fc040240304c6c7000040240304c4607c0e70000402413055f8110437
  | 7, 3, 13 => 0x404c151100f03843700004024030f81503843700004025e804c201b00e700004024130557b1100e7000040240304e3d07c0e700004024b60541f2680e70000304c2007c0f1980e70000400c130552f03c0e7000040240304e3c0540e7000040240304c207900e7001ae0240304c1507c40700004024031d4152541e7000040240304c205f00e7000040240304c151553870000400c131781f03c0e700004024038ec2007c0e7
  | 7, 3, 14 => 0x40240304c952180e700004024032501f0381c7000041707c00c130540e70000400c130c41507c0e7000041b40359c020540e7000041700900c131780e70006f0100900c1307c1c70000402403520201b00e7000048f80900c130540e7000040240304c8a1fc0e70000400c3604c1507c0e700004024ad2981507c357000040240304c151807e70003f0100904c151804470000900c6904c1555c0e7000042f40304c2007c067
  | 7, 3, 15 => 0x930240304c151fc0e7000040240c0801f1100e70000404c151b04403c0e700004024030f8151b00e700004024031841f0381c70003f0100900e4004c157000040240304c1507e3f7000040241507c2c1100e7000040440304c1503c0e70000402403298150384370003f0100900c1307c9770005c0240304c201980e70000400c750541f03c1e70000400c130540f0388170003f0100900c132247f70242500c8c04c1f0381c8
  | 7, 4, 0 => 0x400c362981507c0e70000402403298151b00e7000040240304c1507d0a70000400c1307c8603c0e700004904030081507c0e7000041700900c750541e7000040240304d7607c7e70000900c1307c871980e70000400c130541f03c327000f80fc040240304c1f7000040240304cf91800e7001780248c04c155a00e70000402403008201fc0e70000400c1307c8403c0e7000040240304d141800e7001c31700900c130540e7
  | 7, 4, 1 => 0x49180900c130540e7000099140304c1507c0e7000041700900c13054327000043180900c130800e7000110240304c1f0381c70000900e440541f1980e70000490c0900c130540e7000041700900c132100e7000560100900c132180e700004024a104c151800e7000040240304c600381c70000402413054951100e7000040240302c201800e700004024132e81507c357000040264204c1507c0e70000900c132241f1980e7
  | 7, 4, 2 => 0x45980900c150b00e70000404c1507c4403c0e700004024030f81507c0e7000110240304c15038067000040264804c1507c0e700004024130306c0381c7000040240304c1f039097000044600304d171800e7000042d80c0541f03c0e7000040240304c1507c4c7000040240317c600b00e7000040240391c1507c0e7001180440900c130540e700004024ff04c1f2180e7000041700900c132180e7000042c80904c1f1100e7
  | 7, 4, 3 => 0x4024131fc861100e70003f0100900c132281f7000040240307c2c03800700004170092d80c0540e7000043bc0900c130381c7000560100904c151100e700004024032741f0381c700004024030542c038b77000040240304c151fc55700004024130541f9280e7000041f00304c1507c067000040240304c150380770016f0240302c15038437000040240304c159240e7000bd3e80304c1507c067000040240304c40070817
  | 7, 4, 4 => 0x422c3b04ca207c0e70003f24c0900c130541f70000400c3604c1507c35700004024039381507c0e7000000440900c130800e60000422c3b04c150384370003f0100900c13056277000093e80304c2007c0e701009230020301507c0e80016f0240302c151b00e7000040240304c156380e7000049340304c1507c0e7000041700904c151100e70000400c130564c03c0e7000040240392c1507c0e700004024032981507c0e7
  | 7, 4, 5 => 0x40240304d580381c70003f0100900c260541f70000900c610541f1980e70000422c3b04c151b00e7000040240304e5307c0e700004170030542c03c0e7000040240304d1f1801c7000040243404c151800e7000040240304da62180e70000402413056521100e70000900c131841507c40700004944130541f9400e7000040244704c1f2180e70000900c1393c1f1980e70000900c940541f1980e70003f0100900c020801f7
  | 7, 4, 6 => 0x402413030153040e7000d60440900c130540e7000040255304cb10384370000400c130540f038b77000040241307c441001c7000040cc0304c150384370000402413054449580e701009094030302007c0e800004024034d01507c1e7000da0240302c1507c0e70000402403488130540e700004024039542007c0e70000904c190a01507c0e7000049500304c1507c0e7000040240363c1f2180e7000045980304c1503c0e7
  | 7, 4, 7 => 0x40265c04c151b00e70000900c13054601980e70003f0100900c150b0437000040240396c1507c0e70016f0240302c1507c0e7000040265a0302007c0e7000040245804c1f0381c7000040240304d930381c70000402403030201fc0e70000400c1307c0f0380070000900c13056591980e7000041a80304c2007c0e7000040253304c1507c0e70000900c130541f9604070000900c1307c6695c0e700004024030547f0b00e7
  | 7, 4, 8 => 0x3f0100900c151b02c700004024030541f9900e70000402663030151b00e700004024130541f9880e7000110240304c0d0540e7000040240304c15984437000040245804c159800e7000041700900c130380070000400c130541f97c0e7000040255304cb11b00e7000096700304c1507c407000040240304c159780e7000040cc0304c151b00e7000040240304e5d07c0e7000540940304c151800e70002f0242500c130540e7
  | 7, 4, 9 => 0x40240304e6a0381c700004024039a41507c0e700004024131100e070437000040240304c159a00e70000999c0304c1507c0e70000400c130541f9980e700004024a104c154bc0e7000040240304d2f0381c7000042c80900c131fc0e7000042f40900c130547b7000040240304c1f2187e70000422c3b04c1507c0e70003f0100904c1f2184470000904c0c0546c1980e700004024030541f9940e7001b30240302c1507c0e7
  | 7, 4, 10 => 0x4024032d41507c0e70026e1700900c130540e70000400c020541f9b40e70000402413080601100e700004024031d41f0781c7000040240304c0e070817000040240304c1f039a7700004024031e8150b00e70015a0240304cfe0384370000400c130547f03c0e7000543bc2500c130540e700004024130a0151800e70000400c130540f03a6c7000ef0240304c151980e70000900c9d0541f1980e7000040266b00c130540e7
  | 7, 4, 11 => 0x15a0240304cfe1b00e7000040240304c159c40e700004024ff04c151fc0e700004024130541f1107e700004024130541f9c00e7000040243404c152f80e700004024030541f9bc0e7000040cc0304c1507c0e700004024131b0440381c7000042c80304d1707c0e70003f0100304c1503c4370242500c1307c0e1001c8000040440900c130381c70003f5e8040240304c1f7000040240304c150c9217000040240315c15038437
  | 7, 4, 12 => 0x40240317c2007c0e700004024ad04c1555c3570000900c13055581980e700004024b60311407c0e70000400c130540f9cc0e70003f0100900c0c0801f70003f0100304c151b00f7001cc0240304c1507c0e70003f0100900c1507c2c70000402403054b00b00e700004026630301507c0e7000040240315c151b00e700004024a104c1f2180e70000402403054a90b00e7000040240304e721fc0e7000040240304c1f0c81c7
  | 7, 4, 13 => 0x24030642007c0e600004024b60301f0381c7000040240304c1f9d80e70000400c7a04c1503c0e700009160130541f1980e70016f0440900c130540e70000900c13055931980e7000040240304c86039d3700004024de04c1507c0e7000040240304e7507c1c700004024133e41f1100e7000040240304ca21dc0e7000040240304c5f038437000040240304cc12180e700004024134501f1100e7000040240304c1f9d00e7
  | 7, 4, 14 => 0x402403190150384370000400c3604c1555c0e700004024038e8640540e7000040240304c1f9e00e70003f010b20240304c1f7000040240304c5f1b00e700004024cb04c1507c0e7000040241307c440381c7000042900900c130540e7000040240b0801f1100e70000400c130541f9dc0e7000040240304c7f1001c709403230130081507c0e8000040248c04ca207c0e70000900c13218660384370003f0100900c13054957
  | 7, 4, 15 => 0x400c1333c1507c0e7000040245a04c1507c0e7000110240304c1503c0e700004024130841507c0e70003f0100304c1507c0f70000400c13054b003c0e7000044601345c1f1100e70000402413054c11100e7000040240304c159e40e7000040245f07c2c1100e70000400c13054a903c0e70000900c131781f1980e70000900c131b0861980e7000040240304c65038437000040240315c1507c0e7000040244704c151fc0e7
  | 7, 5, 0 => 0x40240304c651b00e70003f0100900c131fc867000040243404c1f2180e70005900c130541f0384070000402403190151b00e7010090940304c0e070438000049ec0900c130540e700004094030082007c0e7000560fc040240304c1570000904c1511066038437000049e80304c1507c0e70100304c0207c0e0181c80000400c1f0b00f0381c70000900c130552f1980e7000040240304c157100e7000040241305444039d37
  | 7, 5, 1 => 0x110240304c151980e7000930240304c2007c0e7002810240304c1507c0e70000402403a001507c0e70000900c750541f1981e70003f010093fc130541f70000900c1305466038817000040267f04c2007c0e7000040240304c2089c0e70003f0105c0240304c1570000400c130c46507c0e700004024039f81507c0e7000040cc0304c156600e700004024039f42007c0e70000900e7c04c1507c407000043180304c15038067
  | 7, 5, 2 => 0x4024032e81507c1e7001d0024030547f0b00e70000402403a0c130540e70000900c1307c841980e7010090940304c6c0381c8000040240304c1507e827000040240304c5f07c0e70000400c3b04c1507c3270000900c6904c151800e7000045980900c130381c7000040240304c152a80e70000904c151b0441980e700159024030541f0b0407000041700900c2c0381c7000040bc0900c150b00e7000f70100900c130540e7
  | 7, 5, 3 => 0x4024135f0861100e7000044600900c1307c7e7000040241347c1f1101c7000041b40300815038437000040240304c151fc7e70003f0100904c151fc4470000400c131441507c0e7000540940304c1f2180e700004024030542c5940e70000900c1307c861980e700004a140304c1507c0e70000900c130541f198327000110240304c153f80e70100900c020540e078438000040240304c1fa100e7000040240304c0e070b77
  | 7, 5, 4 => 0x40240304c15a240e7000041700304c153340e700004024030802c038437002880100900c132180e70008b0246904c1507c0e70000402403550e92180e70100900c020546c0381e800004024031901507c0e7000fa00c130541f038067002870128600c130541f7000110240304c150800e700004024750a01507c1e7000000240302c1507c556000046140900c130540e70000001009030201b00e6000040243c0541f0b00e7
  | 7, 5, 5 => 0x40bc0304c1503c0e7000040240304cf91fc0e70015a0240304cfe6600e7000040240304c1503a927000040240304c1507e917000040240304d141fc0e7000040240305690a3c0e70003f0100911c130541f700004024032981555c0e70000402413a381fa340e700004a300900c130540e7000041b403008151b00e7000092d80c0541f1980e7001780248c04c1503843700004024130541fa2c0e700004024130568a1100e7
  | 7, 5, 6 => 0x900c130541f2640e7001190100900c131800e700004024d204c1507c0e70000900e930801f1980e700004024030806c0b00e7001d000c130547f03c0e7001230440900c130540e700004024030dc130540e700004024130a01f2180e70000900c13638861980e7000040240315c156600e7000040240304c2007c55700054094130541f1100e70015900c130541f03c407000041700304c0f0381c70000904c1507c441980e7
  | 7, 5, 7 => 0x402403055e40b00e7001591700900c13054407002880100904c151100e70006e010092b4130541f70000402554054e91100e700004024030557c0b00e7000041640304c1503843700004024030541fa580e70000400c130540f5940e7002950940304c1507c0e7000040240304c207e04370000402403a501f0b00e700004024a104c151fc0e7000040240304c7f0381c7000040240302c201fc0e7001780248c04c151b00e7
  | 7, 5, 8 => 0x402403a701307c0e70000904c15638441980e70000400c3404c1507c067000040240304c15a6c0e7000044600304d171fc0e70000402403a681507c0e7000042f4030541f0b006700004025e80546c0b00e7000040240317c7f0b00e70000402403a641f0b00e7000040240304c15a600e70000402403a5c1507c0e7000030541f0b00f1980e70003f0100900c13070437000040f0130541f03c0e70000402413055ed1100e7
  | 7, 5, 9 => 0x4024033801f0b00e70005c024030542c1980e70003f0100900c131b01c700004170090f0130540e700004024032f01f0b00e700004a7c0304c1507c0e7000040240304d682180e7000040240359c132180e7000041b4030081507c0e7000041640304c151b00e700004a780304c1507c0e7000040269d04c1507c0e7000041a80304c8a07c0e70003f0100900c13080607000040240304c2607c0e70000400c130800f038437
  | 7, 5, 10 => 0x4a8c0304c1507c0e700004a880900c130540e7000000bc2500c130540e6001780248c04c1507c0e70000400c130806c03c0e70000900c1305466038b77000040cc0315c1507c0e7001780248c04c153f40e70000422c3b04c151dc0e700004024030801f0b00e70015a0240304ea107c0e70015a0cc0304cfe07c0e700004026a000c130540e7001660240304c151980e7000091a4130541f0383570000402413055f21100e7
  | 7, 5, 11 => 0x4a940304c1507c0e7000040256704c151100e70003f0100900c133e41f7000040240304d7d2180e70000900c610541f038407000040240304c150387b7000040240304c870384370003f0100900c134501f70000400c13055e403c0e70000400c130557c03c0e700004024031e8130381c700004024038b02007c0e70001102403230130540e70005c0240304c15a900e7000000100900c131ec1c60000900c1307c66038007
  | 7, 5, 12 => 0x40a40904c0c0540e7000041640304c1507c0e7000040240304d1f1fc1c700004024031f41507c0e70000402403a981507c0e7000040243404c151fc0e7000000580900c130540e6000043180900c150b00e70003f714040240304c157000090940304c891fc0e70000402403474132240e7000047a0130546c03c0e7000040240304c202540e7000830440900c1307c0e7000041700900c13054dc70000402413055681100e7
  | 7, 5, 13 => 0x2a70940304c1507c0e700004024ac00c130540e700004170bd00c1305406700004024135d9751100e700004024038a81507c0e70000400c133801f03c0e70005c00c130540f1980e70000400c132f01f03c0e7000040240304c6c21c0e700004024030f8152800e70003f01009284130541f70003f0100900c1307c1c7000040240304cb00381c70003f0100900c0b0801f7000040240304ca90381c70003f0100900dc804c157
  | 7, 5, 14 => 0x4024031841507c407000040240304c1503aac700004aac0304c1507c0e7000112f40900c130540e70000900c130547f1980e70003f0111800c1345c1f70016f01009030151b00e700004024130557d1100e700004aa80900c130547b70000900c0b0541faa40e70003f0100900c13054c170003f0100900c5f07c2c7000041a80304c1507c55700004024030faa807c0e70000400c130801f03c0e700004025f704c151b00e7
  | 7, 5, 15 => 0x4024030541f4940e70003f0240304c15198437000040242500c2e07c0e7000040240304c1507eb070000900c190542007c0e7000041700900c133800e7000040240304c6cabc0e700004ab80304c1507c0e7000560100900c130800e7000041700900c132f00e70003f0100900c13055d370000900c6904c1f2180e700004026ad04c151b00e70015a0240315cfe07c0e7000540940304c151fc0e7000040244704c153a40e7
  | 7, 6, 0 => 0x5c0240304c150f40e7002b40100900c130541f70020b0240304c151fc0e70000402403214130540e700004024033b41f0b00e7000040240304c1507eb37000043180304c1503c0e70100900c1307c400181c80000400c130541fac80e700004026b10301507c0e700004024ff04c2007c0e7000000440900c150b00e6000093e8030541f0b00e7000041700900c130800e70000404cec0541f03c0e70000900c1306415038437
  | 7, 6, 1 => 0x402403ad82003843700004024039101507c0e700004024030801f5340e7000040240318415038437000040240304d422180e700004024130807f1100e7000f80100900c2607c0e70000304c190c41507c0e7000091a4130541f1100e700011024031d4130540e7000040240304eb50540e700004024130a0151fc0e70000402403250150384370000900c13064151b00e70003f0240304c151b0667000040240304c1f21c0e7
  | 7, 6, 2 => 0x11024b600c130540e7000fa00c130541f03c0e700004024031d4202540e7001590240304c1f1001c7000040bc0900c130381c7000040244704ce007c0e7000040240304c151ec3570003f0100900c13ae41f70000402403250151b00e700004024ad04c1518035700004024030541fae00e70000900c7a04c151980e700004adc0900c130540e7000041a8030541f0b00e70003f010090d0130541f7000040244e04c151fc0e7
  | 7, 6, 3 => 0x40240304d650381c70000900c13054a91980e7000040240304c1507ebb7000040240304c15ae80e70000400c133b41f03c0e70000402403180860b00e70000402403134200b00e7000040a40900c132180e700011024030ec130540e7000040240304c600394070000402403184151b00e700004024030a02007c0e7001d00240304c7f0381c7000040244704c2007c0e7000000440304c1503c0e60000400c020801f038067
  | 7, 6, 4 => 0x40240c054201b00e70003f0100904c155f04470000400c750801f03c0e70000900c1f0b0660381c70005c024fa00c130540e7000040243c04c1f0381c70000900c130558eaf00e70000900c130641507c0e700004024280541f0381e700009160130541f0384070003f1502500c130541f7000040240304ca21800e70000402413055421100e70003f0240304c1507c667000110240304c150384370000900c13054b01980e7
  | 7, 6, 5 => 0x4024031c82007c0e700004024032501507c0e700004024151802c1100e7000040240304cfe07c7e7000040a40904c151100e700004024030541fafc0e70000900c130541faf80e7000110240304c151b00e7002880fc040240304c1570003f0100900d54054e970000400c130c4151800e7001190100904c1f1100e7000041700900c133b40e70000400c3604c151800e700004024030541faf40e7000040253f00c132180e7
  | 7, 6, 6 => 0x402403ad82007c0e70016e0100900c130540e70003f0100904c280541f700004024031841507c0e70000402403274a207c0e7000f80fc040240304c6070003f0240304c1563866700004024032247f0b00e70000900c13056c21980e700004024132c41fb040e700004026c004c1507c0e7000040240304d892180e7000041700900c750800e7002240240304c1507c0e70000420c110240304c0e7000040240327415038437
  | 7, 6, 7 => 0x40240304c1503ac47000040240304d7c0381c70000402403274151b00e7000090f11e04c1507c0e7000042f40304cf907c0670000422c3604c1507c0e7000040253f04c151100e7000040240304c2007c7e70003f0100904c2007c4470000900c130541fb0c0e7000041706a00c130540e70000400c131808603c0e700004024ad04c1507c3270000400c131342003c0e7000040240307c970b00e7000040240304c153240e7
  | 7, 6, 8 => 0x2c80240304c1507c0e700004024130541fb1c0e70000402413055891100e7000042f40304c1f0181c700004025e804c6c0381c70000402403520201800e7000040240304c5e07c407000040240304c1fb180e70000304c1f03c660381c7000040240304c240800e700004024130541fb140e7000110240304c15038407000040240304c8a07c5570100900c0b0801f038068000f80100900c1f0b00e7000040240304de40381c7
  | 7, 6, 9 => 0x110240304c150380770000400c132247f03c0e7000040245804c150384370000402413030151b00e70005c0240304c660381c70003f0100900c130556870002f0240304c151980e70003f0100900d6704c1570002f0940304c151fc0e70000404c151804403c0e700004024030f8151800e70000900c6904c151fc0e70005c0440900c132180e7000041b4030541f6840e70100900c8c0082007c0e8000110240304c1507c0e7
  | 7, 6, 10 => 0x40240304c15b300e70005c0440904c151100e7000040240304c203040e7000f80100304c1f03c0e7000040240304ecb07c0e7000090f0130541f1980e70003f0100900c135d9757000040240304c151ec1c7000043bc0900c130540e700004024032741507c0e70000900c13055651980e7000040f03b04c1507c0e70000402403298151800e70000400c1307c9703c0e700004b28030541fb240e700004024a104c2007c0e7
  | 7, 6, 11 => 0x49ec5900c130540e70000400c132180f5600e70000900c1308066038437000040240304c1503acf7000043180900c130381c7000f8158040240304c0e7000041700900c1325c0e70003f0100900c130557d700004b380900c130540e700004b340900c130540e7000040240304c20039d37000040d8130541f03835700004024032281f0b00e7000040240304c5e038437000040240304c1f5a40e7000040245804c151b00e7
  | 7, 6, 12 => 0x1102403488130540e700004024030801fb240e700004024031d41507843700004024138c41f1100e7000042f43404c1507c067000110240304c020540e7000040240304c5e1b00e7001190100900c131fc0e700093024030541f0b00e7000090ac0304c150384370000402413030153f40e70000422c092981507c0e7000040253600c1307c0e7000f80105c0240304c0e70000402403056270b00e700004024034d02007c0e7
  | 7, 6, 13 => 0x40245804c1507c0e7000040240304c150c84370000422cab04c1507c0e70000404c151100f5600e70000900c13055e41980e70003f024031a4130541f700009230130541f0391370020a0fc040240304c1570016f0240302c151800e70000900c130557c1980e700004024034f42007c0e7000040240304c840384370000402403550e10540e7000093e80304cf907c0e700004024ad04c1f2183570000900c130806c1980e7
  | 7, 6, 14 => 0x40240304c6c2100e7000040ec130541fb4c0e7000040240304ca207c3270000900c130541fb4ad17000bd00c130541f1980670000400c130541fb400e7000097a0130546c1980e70000400c132281f03c0e7000000440900c130381c60000400c750c41507c1e7000093e80304c1f0381c70003f0100900c130807f7000040243404c2007c0e7000090940304c7f2180e7000040240304c8603843700004024031d4151b01e7
  | 7, 6, 15 => 0x40240304d310540e70005c0440304c156800e70000900c13056d41980e7000041700900c132280e700004024030541f0b05570000400c130c41f2180e70009300c130541f03c0e70000900c133801f1980e70000400c3604c1f2180e7000040240304c6c2180e70000900c132f01f1980e7000040240304c151b03270000422c3b04c151800e70000400c130562703c0e70000402553250b107c0e70003f0100983c0304c1f7
  | 7, 7, 0 => 0x402403055f80b0437001c30240304c1507c0e700004024130817c1100e70003f0100900c13055427000040240304c15b580e700009094130547f1100e700004024a60541f038357000040241305444038437000040241f2182c1100e7000040240304c15b540e7000040241307c44039407000540940304c2007c0e700004024031911707c0e70000900c130801f1980e700004024b6030150384370000400c020801f03c0e7
  | 7, 7, 1 => 0x2880100900c130800e70000402403550203a40e700004024b6030151b00e70008b0440900c130540e700004024031d41507c1e7000041700900c020800e7000040cc0304c151800e70000900c130541fb5c0e700004024132881f1100e7000931700900c130540e7000090940304c1f1001c7000040240304e3607c0e70000402403550e03a40e7000041a8a104c1507c0e7000041a80304c1f0381c7000090ac0304c1507c0e7
  | 7, 7, 2 => 0x900c130547fb640e70003f010290240304c1570100304c020540e0184380000400c150b00f0384370000404c310541f1100e7000040240304ed807c0e7000c60240304c151980e7001840440900c130540e7000040d8130541f1100e700004024130546c1100e7000040240304c1f100007001190fc040240304c1f70000422c3b2741507c0e7000040440900c130540e7002aa0440900c130540e7000040255304cb11800e7
  | 7, 7, 3 => 0x110240304c0c0540e70003f0100987c0304c157000040240304df40800e70000400c151b02c03c0e70003f010094fc0304c157000f80fc040241307c44700004024ad04c150d4b7700004b680900c130540e70000400c130541f03c557000093e83404c1507c0e700004024030801f2680e700004024130a02007c0e7000040240304c1507c3270000900c130818e1980e7000040240304cfd2180e70003f0100900c151802c7
  | 7, 7, 4 => 0x3f0100900c1305589700004024130301541c0e7000040240304c0e0004370000402413054fd1100e7000040240304c1507edf700004024b60301507c0e7000041700900c13054557000040240304ede07c0e70000400c13056dd5600e70000402413180440381c7000041700900c130550370000400c13055f803c43700004024130541fb72db7000110240304d1f0540e70000404c1f2184403c0e700004024030f81f2180e7
  | 7, 7, 5 => 0x402403a4c2007c0e7000110240304c15038357002e20240304c1507c0e70000900c133b41f1980e7000040240315c151800e7000040240304c205a00e7000040240304ee11fc0e7000040240359c130800e7000040240304d8e2180e7000041700904c861100e70015a0240304cfe1800e70000402403054950b00e700004025480801f1100e700004026e004c1507c0e700004024130541f1100e700004024032981f2180e7
  | 7, 7, 6 => 0x110240304c152c40e7002e701009b98130541f700004024ad04c151fc3570015a0100900c131340e70000400c1507c2c03c0e7000040240304c1503ae570000900c750801f1980e7000040240304c6c0380070000900c130646507c0e700004026e404c1507c0e7000040243e0541f1100e70000400c1307c0fb8c0e70016f0240302c154bc0e7000042c80900c1f0b00e70000900c130558e1fc0e70003f0100304c151800f7
  | 7, 7, 7 => 0x40240304c7f039407000040240304c461fc0e7000040240304c205f40e7000040243c04c155080e7002e90240304c1507c0e7000560100900c150b00e70003f170110240304c157000040240315d7607c0e700004024130558e1100e700004024032e82007c0e70006a00c130541f1980e700004ba00900c1307c1c70100904c0c0541f03832800004024a60541f1100e7000040240304cd90800e70000400c0c0801f03c0e7
  | 7, 7, 8 => 0x900c13134201980e70100900c130807f0380680016f0240302c1f2180e7000040240304ca21fc0e70000400c130549503c0e7001780440900c130540e7000041700900c0c0800e7000040240304d982180e7000040244704d760540e700004024ff0541f0b00e7000041700900c150b00e7000040240304cd80540e700004ba80900c130540e700004024031fc860b00e7000040ec130541f038327000040240304c5f1800e7
  | 7, 7, 9 => 0x402403190151800e700009bbc0304c1507c0e70002500c13055171fc0e70000402403274151dc0e70000402403108130540e70000400c130c4151fc0e70000900c6904cbc07c0e70000900c130546603aee7000040240304c15bb40e70000400c3604c151fc0e7000042c80304c1f03c0e70000402403bb01f0381c7000040240304c15038d37000040241307c44bac0e700004024750a02007c0e70000900c13180861980e7
  | 7, 7, 10 => 0x3f0100304c1503d587000042c85c0240304c0e700004026f304c1507c0e70000402403bc81507c0e7000040248c2741507c0e70000900c13056f11980e7000041700304da02180e70000422c3b04c1f2180e700004024151fc2c1100e70000900c6904c2007c0e7000040242b00c130540e7000040240304c2407c0e70000422c3b04c1507c32700004024a104c8a07c0e7000040240304c651800e70000900ef004c1507c0e7
  | 7, 7, 11 => 0x402413bd41f1100e70000400c131fc8603c0e7000930240304c1f0381c7000040240c0541fbd00e7000040240304d072180e70000402402030151b00e700004024032b82007c0e70000904c15180441980e7000560100304c1503c0e7000f80fc040240304c7f70016f0240b0541f1100e7000048100900c130540e7000040240304e270381c70000900dbf02c1507c0e70000402413055981100e7000040240307c2c1001c7
  | 7, 7, 12 => 0x40cc0304c1f2180e70000452c0304c1f0381c70000900c1307c971980e7000040240304c15be00e70000402413030151dc0e700004024470541f0b00e7000043fc130541f03c0e70000402403bdc130540e7000041700900cf10540e7000040240304ce80540e70000900c132247f1980e7000041700304c1503c0e70026e0240304c1507c0e70000477c0900c130540e7002f60248c04c1507c0e7000042f40304c15508067
  | 7, 7, 13 => 0x4170093fc130540e70000900c130541fbf40e7000040240304c205080e700004024b60301541c0e700004026fc00c1307c0e7000f80240304c1f1980e7000040240304c15bec0e7001d00440900c130540e70000402403520201fc0e70000417013055a01100e70000400c310541f0381e70000900c13056fa1980e7010090940304c1f0390980000900c13056f91980e7000040240304c154a40e7000110240304c151100e7
  | 7, 7, 14 => 0x404c151fc4403c0e700004024030f8151fc0e70000402413134151100e70000402413055071100e700004024036f82007c0e7000110240304c150381c7000040a42500c130540e7000040d0130541f0380670003f0242500c130547f70003f0100900c130544370003f0100900c1f2182c700009c000304c1507c0e7000040240304c15bfc0e70003f0100900c1307d4070000900d0e04c1507c0e7000040240304c15bf80e7
  | 7, 7, 15 => 0x402403298151fc0e70000402403080600b00e70003f010030d8130541f70003f0100900c130546c7000040a40900c130800e700004024134441507c0e7000040cc130541f1100e7000041700900c133d80e70000900c130641538c0e70000400c1307c0f1001c70003f0100900c132881f7000040243604c1507c35700004024030b00e070437000041b403008151800e7000040240304c1f039cf70000900c13c081fc040e7
  | 7, 8, 0 => 0x4024030541f0b07e70003f010090541f0b04470102500c020301507c0e80000422cc600c130540e7000041700900c131001c7000040240304c15c0c0e700004164031841507c0e700004024031b02c0381c7000040240304c203980e70000411c130541f03c0e7001780248c04c151800e70003f0100304c310541f7000047b00900c1307c0e7000040240304c156a00e700004024a104c1507c557000040240304c1f1541c7
  | 7, 8, 1 => 0x41640304c151800e7000040240304c156c00e70003f0100304c1f2180f7000110240304c150387b70000900c132281f1980e7000041700911c130540e7000040240304c20c180e7000040240315c1f2180e70015a0100900c6407c0e700004024031e8130540e700000024031841507c406000040253f00c130800e7000110255300c130540e7000040240304df807043700004024031d41f03800700305024030541fc100e7
  | 7, 8, 2 => 0x3f0100900d480801f70003f0100900c130541f70000402403c241507c0e7000040240304c158780e70003f0100900c13054fd70000900c1307ed21981c70002500c130541f0392e7000040270804c1507c0e7000040240304c15c1c0e7000560fc040240304c8670000900c13056271980e700004024033e41f0b00e70003f0100900c131801c7000040240304c206240e70000400c1303c0e07043700004024034501f0b00e7
  | 7, 8, 3 => 0x400c131b00f0381c700004024a10541f0b00e70016f0240302c151fc0e7000040240304c156e00e7000040240307c2c0381c70015a024133f81f1100e7000110240304c0b0540e700004024136e8151100e700004884030081507c0e7000040240304c772180e70000400c130806003c0e7000040240304c151dc32700004025f70541f6900e7000040240304c1507f0a70003f0105c0240304c8670000900c020801f1980e7
  | 7, 8, 4 => 0x4024130541fc3c0e7000044600345c1f0b00e700004024031d46507c1e70000402403054c10b00e7000040240304d572180e7000040240304c151ec1e7000040270e04c151b00e70030d0240304c1507c0e70000402403c301507c0e70000400c130541f03c7e70003f010130541f1100f70003f0100900c3e0541f7000040248c04c1507c32700004c2c0304c1507c0e7001590240304c1510043700004024570541f1100e7
  | 7, 8, 5 => 0x40240304c15b080e7000040240304c1507f137000040240307dd50b00e70000400c13c481f03c0e7000040240304c950381c7000046ec130541f03c0e70003f0100900ca60541f70000422c3b04c151fc0e7001590240304c151b04070005c0440900c130800e700004024030542c039d370000402403c44130540e700004024037481f0b00e700004024037e81307c0e7000040240304c15c400e7000560fc0402413054447
  | 7, 8, 6 => 0x40271600c130540e7000040241317c1f1100e700004024130541fc540e700004024031901f2180e70000400c133e41f03c0e700004c500304c1507c0e7000040240304c6021c0e70000402413054771100e70000400c134501f03c0e700004024ff04c1507c7e70003f0100900c130558e70000900c150b066038437000041700900c130547e70003f0105c02413054447000040243c04c15038437000040267e0541f1100e7
  | 7, 8, 7 => 0x40240304c1507f1970006d0440900c130540e70000904c1f218441980e7000041700900c134500e7000040240304f180381c700004284130541f03c0e70000400c1307c0f0381c70000900c151b02c1980e70000400c0b0801f03c0e7000040f03604c1507c0e7000040243c04c151b00e700151010bd00c130541f70000402413055571100e7000040240304c2e07c0e70000900c130541f198557000040240304c15c5c0e7
  | 7, 8, 8 => 0x41700900c0b0800e700004024640541f1100e700004024340541f0b00e7000041645804c1507c0e7000040240304c060704370000400c13054c103c0e70000400c5f07c2c03c0e7000090940304c155f40e7000560100900c130381c7000040240304c15c680e7000040255304cb11fc0e70000900c13055f8198437000044603300c1307c0e7000040240304cf31b00e7000041700900c133e40e7000040cc0304c151fc0e7
  | 7, 8, 9 => 0x3f0100900c13055987000040267c04c1507c3570000402403550132240e700004024ff04c1f0381c7000040271b00c130540e70000400c130540f039d37000040240359c020800e700004024131941f1100e7001590240304c1507c4070000417009284130540e7000041700900c130381c7000040240347c1f0b01c70000020c110240304c0e6000040bc0900c130540e70000400c130800f5600e70003f0100900c151fc2c7
  | 7, 8, 10 => 0x40271c04c1507c0e7000041b4030081f2180e7000041640304c5e07c0e70000900c0b0541f1001e7000044605c00c1345c0e7000040240304c155940e7000041700900c5f0b00e7000040240304cb107c7e7000042f40304c150184370000900c13064151800e700004024ad04cbc07c3570003f0240304c1518066700004a300904c151100e7000041f03b04c1507c0e70003f5bc0900c0b0541f70000304c1503c66038437
  | 7, 8, 11 => 0x3f0105c00c13055a07000042f40304c151b00670003f0108b0ec130541f700004024030541f6501e70000900c133d01507c0e70000900c0c0801f1980e7000040240304ce003843700004024131fc440381c70000304c151b00f1980e700054094030541f0b00e70102500c130801f038068000040940304ca207c0e7000040240304cbc0384370000900c1507c2c1980e7000040243c04c1507c0e700004024ad04c2007c357
  | 7, 8, 12 => 0x2880100900c150b00e7000040240304c1f03b1f700004c780900c130541f7000044600900c5707c0e70013e0100900c1307c0e7000040271d04c1507c0e70000900c130541fa900e7000040240315c151fc0e7002110100900c130540e7001780248c04c1f2180e70015a0240304cfe1fc0e7000090940304c201fc0e7000040240304c2003843700004025d904c1507c3570000402403250151800e700004024155f02c1100e7
  | 7, 8, 13 => 0x41b4020541f1100e70100900c130080e070438000040244704c1f0381c7000040243b04c1507c327000040240304c1fc840e70000900c13054951980e7000040240304ce01b00e70000400c1347c1f03c1c70003f0100304c151fc0f70003f0100900c13134157000040d0130541f03c0e70000400c3604cbc07c0e7000040240304cbc1b00e700009c808c04c1507c0e70003f0100900c130550770000402403184151800e7
  | 7, 8, 14 => 0x3f0103300c130541f700004024030081f0380070000402403c981507c0e70000400c130c42007c0e7000b20240304c1f1980e700004024030801fc940e700004c900900c130540e70000900c130641507c1e7000040240304ca02180e70000400c130572303c0e70000400c3604c2007c0e7000040240304c201b00e7000040240304c1507cdc7000040240304c860387b700004024031846307c0e7003220248c04c1507c0e7
  | 7, 8, 15 => 0x100900c130086c0381c80016f024030541f5340e7000040240319c1507c0e7000040240304c157900e7000040240304c15ca00e7000041700900c1347c1c7000040242007c2c1100e7000040240304c155f00e700004170090d0130540e7000041640304c1f2180e700004027270301507c0e70003f0100954c132c41f7000040255304cb12c00e7000542c82500c1307c0e700004024280541f0b00e70000900c156382c1980e7
  | 7, 9, 0 => 0x402413054440387b7000040240304c7fa100e700004024130a0152540e7000560240304c151980e70000900c133f81fcb40e7000040272c04c1507c0e7000f80100900c13cac1f70000404c155f04403c0e70000900e930541fca80e7000042f40304c1507c067000040240304c5f1fc0e7000040240304e9907c0e700004a8c130541f1100e7003290940304c1507c0e7000110240304c151800e70000304c1507c0f1980e7
  | 7, 9, 1 => 0x2425230130301507c0e80000402403055680b00e7000040240359c150b00e7000040240304c203f40e700004164130541f1100e70000402403cbc2007c0e7000040240304c15b500e7000093fc130541f1980e7000541702500c130540e70005c0240304c151980e7000042f4030f81507c06700004024030541fcb80e7002880100304c1503c0e70000400d54054e903c0e70000402413054a01100e70000900c131fc861980e7
  | 7, 9, 2 => 0x40240304ced038437000000103604c1507c356000040240304f31038437000ef0440900c130540e7000040240304c2007c4c70000404c280541f03c0e70000304c156380f1980e7000040240304c651fc0e70001102403550130540e70000402403cc01507c0e70000402403190151fc0e7000040240304c1f1f81c70000400c130541f37c0e70003f0100904c1f1101c7000093e80304c150384370000402403274151800e7
  | 7, 9, 3 => 0x93e80304c151b00e70000402403298bc07c0e700004024035d9750b00e70000904c151fc441980e7000da0100900c131340e700004024133b01507c0e700009230130541fccc0e70003f0100900c570541f700004027320301507c0e70000404c2007c4403c0e700004024030f82007c0e70000900c130541f0f40e7000040243c04c1507c357000041700900c790540e70003f5680900c133f81f70003f0100900c136e8157
  | 7, 9, 4 => 0x400c130541f4ac0e700004024581841507c0e7000040240304ced1b00e700004024032982007c0e700004024030557d0b00e70000400c130541fce4067000040240304c15ce00e7000041700904c280540e70000900c1307c661001c7000040243404c1507c067000043180900c130540e7003370440900c130540e7000040273604c1507c0e7003350248c04c1507c0e700004024031d420038437000040240304c15cd00e7
  | 7, 9, 5 => 0x402403cf02007c0e70000400c130556803c0e70000400c750c42007c0e70000400d6704c1503c0e70000900c750641507c1e700004024a104c1f0381c700004024036fc1507c1e700004024031d4201b00e70003f0100900c130547770000911c130541f1980e7000040273b04c1507c0e7000041a80304c15038437000040273a04c1507c0e7000040240304c206380e70005400c130541f2e40e7000041700904c201100e7
  | 7, 9, 6 => 0x4024030301f038007000040255411c153a40e7000040240304cc10381c7000041b403008151fc0e70003f0100900c13055577000041a80304c151b00e700004024132241f1100e70000402403cf81507c0e7000040245804c151800e700004024031845e07c0e70003f0100900c1317c1f7000000100900c2607c0e6000040243c2d41507c0e700004026050541f0b00e7000040241307c871100e7000040240304f3d07c0e7
  | 7, 9, 7 => 0x40240304c5e1800e70000400c130541fd080e700004024030807f0b00e7000096b0130541f1980e70000900c131980e07043700004024130541fd040e700004024030542cd000e70000400c135d97503c0e7000000440900c130540e6000093e80304c1507c0e70000900c690541f0b00e70000900c130641f2180e70000400c130541fcfc0e7000040240304c0e071d37000da0240302c2007c0e70003f0240304c1f218667
  | 7, 9, 8 => 0x4024032501f2180e7000040240304c1507f47700004170094a0130540e70000900c13080601980e7000093e80304c15d180e70016f0240302c2007c0e7010090940304c150387b8000093e8030f81507c0e70003f0100900c131941f7000040240304d7503b457000040240304c206600e70000400f4404c1507c0e70003f0100900c640541f70000400c130557d03c0e7001780248c04c151fc0e700004024a104c15d0c0e7
  | 7, 9, 9 => 0x110240304d000540e7000040240304c97038437000041a80304c1507c0e7002031700900c130540e70000900c1305466d300e700004024031d4151801e70034b024130541fd280e700004024031841f2180e70000904c190541f1100e70000900c130541f1987e70003f024130541f110667000040240304c1fd240e7000040243404cf907c0e70000900c131b0660381c70000900c13057481980e700004024031d42007c0e7
  | 7, 9, 10 => 0x31a4130541f03c0e7000f80100900c1303843700004d400900c130540e7000048dc0900c130540e7000040240304c841800e7000830440900c130540e70003f0100900c131fc1c7000040243404c1f0381c7000040240304c1503b4f7000041700304c206800e70000402403055420b00e7000040265a0301507c0e70000402403d381507c0e70000422c3b04c2007c0e7000041640304c151fc0e7000040274d04c1507c0e7
  | 7, 9, 11 => 0x40240304c151fb557000040240304c6c25c0e7001190100900c1f0b00e7000e50100900c130541f70000900f5404c1507c0e7000040240304c602180e70000400c130807f03c0e70000900c133e41f1980e700004024940541f1100e700004024130546cd4c0e7000040240304c2041c0e7000040240304c15180327003520940304c1507c0e70000900c134501f1980e700004d440304c1507c0e7000110240304c150381e7
  | 7, 9, 12 => 0x5c024031a4130540e7000f80100900c131b00e70000900c0b0801f1980e7000040240304f5a07c0e7000040cc0304c2007c0e7000040275904c1507c0e7000040275804c1507c0e7000040240304c1503aee70003f0100900c130981f700004024610541f1100e7000040a40900c150b00e7000040240304f5707c0e7000110240304c1f2180e7003560100900c1307c0e7000040240304c1f154e7700011025e800c130540e7
  | 7, 9, 13 => 0x40240307c2cd700e70002500c130547f038067000040253f00c150b00e70003f0100900c2007c2c700004024b6030151800e7000040240304c150f40e7000040240304c15bc40e7000041700900c131ec1c700004024135f0440381c700004024130306c2180e70035b0100900c130541f70000900c8c04c1f1001c7000540940304c1f0381c700009284130541f1980e70000900c1307c660381c70003f0106d00c020541f7
  | 7, 9, 14 => 0x43bc0900c132180e7002880100900c130381c7000040275f04c1507c0e70000400c130554203c0e700004024032741f2180e70000402403550e90381c7000040240304c1503a1870100900c130801f0383280000900c130541fd780e70000402413054601100e70011800c1345c1f1980e70003f5e009230130541f700004024032741507c3270000402403d742007c0e70000900c13054c11980e70000900c5f07c2c1980e7
  | 7, 9, 15 => 0x402403900130540e7001190100304c1f03c0e7000041700900d000800e70000402403d8c1507c0e70003f0100900c130547b7000040240304c8a0384370000402403055890b00e7000040245804c5e07c0e7000ef0240304c151fc0e7000040240304c15d880e700011024130541f1100e70000900c13d841f1980e700004024130557cd800e70000900c134d01507c4070000900c1305466039d37000040240304c7f21c0e7
  | 7, 10, 0 => 0x9d94130541fd900e700004024130301507c3270000400dbd0801f03c0e7000f80100900c1307c0e70000400c151802c03c0e70003f0105900c130541f7000040a40304c1503c0e700004024036442007c0e7000040240304c15be80e7000041640304c152a40e7000040240304c15be40e700004024032481f0381c7000040240315cfe07c0e700004024130a01f0381c70000900c13638660381c70003f0100900c13054a07
  | 7, 10, 1 => 0x40240304c15da40e7000000103b04c1507c326000040240315c2007c0e7000040240304c865600e70003f0100900c1305768700004024030541fc97677001190105c0240304c0e7000000242b00c130540e6000042c80900c2e07c0e7000043bc0904c151100e7000040240300820038437000040240304c8a1b00e7000040240304c1fd980e7000040249d0541f1100e70016f1a80302c1507c0e7000930240304c15038437
  | 7, 10, 2 => 0x40240304d932180e7000560fc040240304c207000040240304c15da80e7001e30240304c151980e70005c0440900c150b00e70000900c13064151fc0e7000930240304c151b00e70000900c1347c1f1981c7000110240304c1542c0e70003f0240304c151fc667000090d0130541f1980e7000044fc0304c1503c0e700004024130546c6400e70003f0100304c2007c0f70000402413056cc1100e7000930240304ca207c0e7
  | 7, 10, 3 => 0x2500c130541fdc00e70003f0105c0240304c207000040240304c600380070000400c130558903c0e70000402403dbc1507c0e7000040240304c15db80e7000040240304d680381c7000090940304c153f40e70000402403db41507c0e7000040240359c130381c700004024031d44d0800e700004db00900c130540e7000040245804c1f2180e70008b0948c04c1507c0e70000402403008201b00e7000040240304c15dac0e7
  | 7, 10, 4 => 0x3f0100900c132241f70000402403184151fc0e70000904c155f0441980e7000040240304c15154437000040240304c2055c0e70003f0100900c1307c87700004dd00900c130540e70000400c3e0541f0380670000400c130541fdcf7270000402403250151fc0e700004024030801fc100e7000040240304cbc55c0e70000402413054445600e70000402403bb01507c0e7000040240304c201dc0e700371ba00900c130541f7
  | 7, 10, 5 => 0x40240304c1fb481c70000900c190541f0381e7000560100900c130544370000900d54054e91980e7000040277804c1507c0e7000041737700c130540e70000402403dd81507c0e7000040267f04c1507c0e7000040240304c1589c0e7000040241321844038437000040240304d7d0381c7000f80fc04024030981f700004024130541fdd40e70000402413055931100e7000040240304d2f2180e700004a140304c2007c0e7
  | 7, 10, 6 => 0x2880240304c151980e7
  | 8, 0, 0 => 0x40253f00c130541f03a0000100900c130541f8880e8000042f40900c130540e10e000568040240304c151800e8000040240304f7a0546c03a0000100900c13c081507c0e80000400c13056dd07c0f03a0000100900f7904c1507c0e8000040240304c1507ed203a0000240304c152c41f1980e800004024030541f1802c03a000010290240304c1507c0e8000000100900c020801f039c00010090940304c151800e800004024130541f0b04403a000000930240304c1507c0e7
  | 8, 0, 1 => 0x4024031d4150801f03a000568040240304d7607c0e8000000100900c130541f155c000100900c130577b1fc0e8000040240304c3e0541f03a0000100900c8c04c1507c0e8000042f40900c130546c03a0000100954c0304c1f0381c8000040240323013054fd03a0000100900d540541f0b00e8000000100900c150b00e10dc00010ef0242500c130540e80000402403520130801f03a0000100900c13cbc1507c0e8001780240304c1507c6603a0000100900c130541f0395d8
  | 8, 0, 2 => 0x40240304ea10541f03a0000100900c7504c151b00e8000040240304c1507f4a03a0000100900c1302c1f0381c800004024031a4130541f03a0000105c0240304c151800e800004df40900c1307c0e0720000100900c13df01f0381c8000040240304ca60541f03a000000040240304c157e0437000040240304f7a0541f03a000000040241307c861100e700004024031d4130540e10e00000004024030546c0b00e70000400c130541f1800f03a0000100904c1507d751100e8
  | 8, 0, 3 => 0x1d00240304c1507c6603a000011180240304d1707c0e8000040240304c15dfc1f03a00001003550130541f03c0e8000042f40900c130541f03a0000100900c13055171fc0e8000000fc040240304c15181c000000400c130540f038437000040240304c151808603a0000100900c13df81507c0e800004024b600c130540e10e0000240304c1507c441980e80000402403cf0130541f03a0000100900c133841507c0e80000400c7504c310541f03a000170110240304c1507c0e8
  | 8, 0, 4 => 0x40240304f810541f03a0000100900c3b04c151b00e8000040240304c151fc2c03a0000105c02403550130540e8000000100900c0c0801f039c000000400c130546c03c0e7001780100900c130556803a000010092d80304c151b00e80003f0100900c130541f68200001009e000304c1507c0e8000000100900c1507c2c039c00010bd024030f81507c0e80000900c130541f1980e0720000100304c1507c0f86c0e8001590100900c130547f03a0000100900c3b04c15038438
  | 8, 0, 5 => 0x40240304c2007ce903a000000042c80900c1307c0e70000954c0304c1507c6603a000e0c040240304c1507c0e8000040240304c157e06003a0000106d0240304c1f0381c8003370105c0240304c1503a000000040240304c152540e7000040240304c890547f03a0000100304c1507c0f5600e800004024031d4130541f03a0000fc040240304c2007c0e80016f0240304c0b0541f03a0000100900c135d81f2180e8000040240304c15e081f03a0000100900c130569007c0e8
  | 8, 0, 6 => 0x40278600c130547f03a000010095504704c1507c0e8000040242500c1307c8603a0000100900c3b04c1507c0e800004024ad00c130546003a0000100900c130540e100438000000100304c1507c0f039c000100900c1507c2c0381e800004e140900c130541f03a000010092d80304c1507c0e800004024135d81507c4403a0000100900f8404c1507c0e8000f80100900c130541f03a0005e00900c8c04c1507c0e8000040240304c1507f3903a000012210240304c2007c0e8
  | 8, 0, 7 => 0x15a0100900c1307c8603a0000100900c130541faa40e800000010093fc130541f039c000100900c130546c038408000000105c0240304c15039c000240304c0b0541f1980e8000000100900c131fc86039c000fd590100900c130541f8000540242500c130541f03a0000100900c130541f8640e8001590100900c13054a903a0000242500c130541f1fc0e80000402403474130541f03a0000fc040240304c1545c1f800000158040240304c15039c00010097a0030541f0b00e8
  | 8, 0, 8 => 0x4170110240304c1503a0000100900d9104c1507c0e8000040240304c1507f7303a00056804024130541f1100e8000040240304d1f0558903a000011e800c130541f03c0e8000000100900c1307c40071c000105c0240304d000540e8000000100904c151fc44039c000100304c1507c0f0381e8000040240304c1507c0e4ba00001009094130541f1100e8000040240304f5d0541f03a0000108b024ad04c1507c0e80003f0100900c130541f0b20000100900c130541f03b878
  | 8, 0, 9 => 0x41700900c1307c8603a000010097dc0304c1507c0e800004170097a00304c1503a0000100900c1315c1507c0e8000044600900c130546003a00001009e240304c1507c0e8000040240304c020540e10e0000100900c130541f03b8880006d0240304c1507c6603a000000040244704c1507c0e7000040240304c1f1800e0720000105c0240304c150381e80000402403008150801f03a0000100900c130541f0384080000400dbd04c1507c0f03a0000100900c130541fb640e8
  | 8, 0, 10 => 0x402403b98130541f03a0000100900c130541fc100e8000040240304d760547f03a0000100900d5404c1f0381c8003050100900c1507c2c03a000000040240304c0e07043700004024ad04c1507c0e0d60000100900c130541fbd00e8000040240304c020546c03a0000003f0100900c1307c867000040240304c151800e74e0000100900ead04c1507c0e80003f0100900c130541f5d60005bc04024030301507c0e80000402403e28130541f03a0000100900c1305460038068
  | 8, 0, 11 => 0x40240304c020541f03a0000100900c137e01f2180e8000040240304c2007da003a0000100900c137e01f2100e80038c0100900c130541f03a0000100900c130541fe2c0e8000000100900c130541f1f9c00734040240304c1507c0e8000000fc04024130541f111c000100904c1507c861100e8000040240304db20541f03a000000040240304c6c0381c700004024b600c130550703a000000040240304c201800e7000040240304c156381f03a0000105c024130541f1100e8
  | 8, 0, 12 => 0x100900c1307c0e071c00000040240302c2007c0e70000900c130541f1806603a0000108b0240304c151b00e800004024ad00c1307c8603a0000105c0240304c1542c0e8000540100900c1507c2c03a0003e03f0100900c1307c0e800004024030541f1fc2c03a000000040240304cf907c0e70000422c0900c132881f03a0000100900c130541fb700e8000000100900c134501f039c00010090940304c151fc0e80000422c0900c130540e10e0000100900c131901507c0e8
  | 8, 0, 13 => 0x100900c130540e74dc00000044600304d1707c0e7000000100900c13054c1039c00000040240317c1f0b00e70003f0100900c135d81507e0000100900c1347c15038438000040240304c0c0540e10e0000102500c130551707c0e80000402403030150801f03a000012410240304c1507c0e80000402413055f807c4403a0000100900c130578d07c0e80003f012e80240304c1507e000568044600900c1307c0e80015a0100900c130547f03a00000004024a104c1507c0e7
  | 8, 0, 14 => 0x3290100900c130541f03a0001500400c130541f03c0e8000040240304c150383510e000010b20240304c1507c0e80000400c130541f1fc0f03a0000100900c131341507c0e8000049440304c1507c0f03a0000100900c1347c151b00e8000040240304c0c0546c03a0000106d00c130081507c0e80000900d5404c1507c6603a0000000900c130546603843700004024ad04c1507c4403a000564040240304c2007c0e8000040240304f8e0541f03a0000100900d6b04c1507c0e8
  | 8, 0, 15 => 0x540105c0240304c1503a0000100900c130546c0383580003f010090940304c1507e0000105c0240304c151fc0e8000040279100c130541f03a000011840240304c1507c0e8000040240304c1507c0ee420000100900c1307c0e0781c8002870fc040240304c1507e0000000900c130546c1980e7000040240304c1507f2d03a0000100900c130801f0b00e800004aa80900c130541f03a0000108b0240304c1507c0e80000900c130541f19abc03a0000100900c13e3c1507c0e8
  | 8, 1, 0 => 0x16f0100900c130546003a0000100900c13054b11b00e80003f568040240304c1507e0000100900c130301507c0e8000040240304c1f2180e01a0000100900d480541f0b00e8000040240304c151839203a000dc4040240304c1507c0e8000000100900c1347c1f071c000100900c7504c6507c0e8000000fc040240304c151fdc00000040243404c1507c0e7000044600900c1307c8603a0000100900c130547f2180e8000040240304c152c40e10e000010097a00304c1f0381c8
  | 8, 1, 1 => 0x4024130541f1100e01a0000105c024031e8130540e8000040240304c151800f03a0000100900c130541f1001c8000040277700c130541f03a0000100900c130541f038358000000100904c155f044039c000100900c136e81507c0e8000044600904c1507c4403a0005e0040240304c151b00e80000402403160130541f03a000000540940304c1507c0e7001ae0100900c130541f03a0000000900c130541f1980e7001780100900c130540e10e0000100900c1347c1507c0e8
  | 8, 1, 2 => 0x100904c2007c44039c000100900f9304c1507c0e800004024ad00c130547f03a0000100900c13054440384380003f0105c0240304c1507e0000100900c13054601980e8000000100904c280541f039c005bc040240302c1507c0e8000000240304c1563866039c0001003520130541f03c0e8000560fc040240304c1507e000010bd0240304c152800e80003f01009a180304c1507e000002880100900c130540e7000000100900d54054e9039c000100900c13055f81fc0e8
  | 8, 1, 3 => 0x40240304c150806003a0000fc04024030541f0b00e8001d00100900c130546c03a0000100900c130546c1100e8000040240304c1507e6d03a000025e800c130541f1980e8000040240304c150381c10e0000100900c130541f6500e8001780100900c130541f03a0000100900c13054fe1800e80000900c130541f1980e07a0000105c02403520130540e80003f0100900c130541f21a0000240304c0b0541f038408001d00100900c130540e10e0000fc040240304d3d0541f8
  | 8, 1, 4 => 0x3f0100900c13055f807e0000100900c130541f6840e800004d480900c130541f03a0000100954c0304c15038438000040279600c130541f03a0000100900c130541f03a61800004024030541f3a42c03a0000100900c130540f5600e8000040240304c15e541f03a0000100900c130546c0381c8000000100900c1305568039c000118a1700900c130540e8000000100900d6704c15039c000100900c130541fe500e80000900c130541f1996303a00001009c9c0304c1507c0e8
  | 8, 1, 5 => 0x40240304c610541f03a0000100900c130541f03adb80003f0100304c1507c0f03a000011180240304c151fc0e8001d00100900c130541f03a0000100954c0304c151b00e8000540100900c1307c0e072000000040240304c155f40e7000040240304c1f1fc0e0720000100900c132501507c0e8000040240304c1507c4403a0005bc040240304c154bc0e800004024b600c0c0541f03a0000100900c135d82007c0e8000000100900c135d975039c000100900c130541f6900e8
  | 8, 1, 6 => 0x40240304c1507e5803a000e68040240304c151b00e8000040240317c1507c2c03a0000fc041700900c130540e8003990100900c130541f03a0000100304c1507ce903c0e8000040240304c1f21b9803a0000105c0240304c155940e8000040240304dad0541f03a0001583f0100900c130540e8000040240304c0b0540e10e00001009cc80304c1507c0e8000040279700c130541f03a0000100900c130547f038068000040240302c150801f03a0000fc04024ad00c130541f8
  | 8, 1, 7 => 0x15a0100900c130801f03a0000100954c0304c1507c0e8000040259c00c130541f03a0000100900c130541f03b9c8000041700900c13054e903a000000040240304c201fc0e70000402403230130546003a0000100900c135101507c0e80039b0100900c130541f03a0000100900c1302c151b00e800000024031a4130541f039c000100900c130c41507c0e80015a0100900c133f81f03a0005bc040240304c1f2180e8000040242500c130801f03a0000100900c3604c1507c0e8
  | 8, 1, 8 => 0x4df40900c130541f03a00001009e800304c1f0381c80039a0100900c130541f03a0000100900c130577c07c0e8000040279f00c130541f03a0000108b0248c04c1507c0e80000402403e78130541f03a0000106d0240304c150384380000900c7504c190541f03a0000100900c132741507c0e80016f0100904c1507c4403a0000100900dbf04c1507c0e8000040240304c1507f9d03a0000108b0240304c151dc0e8000040240304c1f2180f03a0000100900c130541f0387b8
  | 8, 1, 9 => 0x10290240304c15039c001500900c130541f1980e800004024130541f1100f03a000001190100900c1307c0e70000900c130541f1fc6603a000b9c040240304c1507c0e80003f0100900c130541f01a0000106d0240304c151b00e800004024035201307c0e072000010bd0240304c151800e8000040240304c1f2186603a0000100900c1302c1507c0e8000040240304c1507f7003a0000fc044600900c130541f800004024030541f0b1a203a000000040240304c155080e7
  | 8, 1, 10 => 0x41b40900c130541f03a0000100900cab04c1507c0e8000040248c04c1507c0e0d60000100904c153f81f1100e800004024030080c0541f03a0000100304c1507c0f6f00e80000402403e84130541f03a0000100900c7504c151800e800000010094fc0304c15039c000003f0100900c130801f700004024030541f6802c03a0000100904c1507c441980e8000040248c04c0c0541f03a000010099680304c1507c0e8000041700900c130801f03a0000000402403054600b00e7
  | 8, 1, 11 => 0x3f0100900c1307c0e0720005bc040240304c151fc0e80000400c136681507c0f03a0000100900e7c04c1507c0e800004024031d4130541f07a0000100304c1507da003c0e8000040240304c207e01f03a000e8c040240304c1507c0e8000040248c04c152c41f03a0000100900c3b04c151800e800004024130542007c4403a0000000400c130546003c0e700004024b600c130546003a000e88040240304c1507c0e8000040240304c1507dc703a000000040240304c156240e7
  | 8, 1, 12 => 0x4024032301307c8603a0000100900d5404c1503843800004024130541f1136003a000010090f0130541f038068000040240304c1f3a40e0720000100900c13056dd07c0e800004024ad00c130801f03a0000105c0240304c156800e80000422c090ec130541f03a00056404024030541f0b00e80000402413a381507c4403a00002403520130541f1980e800004024030551707c2c03a000010092b40304cbc07c0e800000170110240304c15039c005e0040248c04c1507c0e8
  | 8, 1, 13 => 0x10092b4130541f0d5c00010bd0240304c1f2180e8000040240304c153f87f03a00001009230130541f1100e8001590100304c1507c0f03a0000100304c1545c1f03c0e8000040240304c151fc6603a0000000400c130540f5600e7000040240304c151800e102000010092d8130301507c0e80000402403550130546c03a000010090cc0304c1507c0e8000040240304c1507c0e44e000150040240304c155f40e80000402403764130541f03a0000100900c130547f03c0e8
  | 8, 1, 14 => 0x402403550130541f03a000011180240304c2007c0e8000000242500c130547f039c00000040240304c15038437000000100900c1f2182c039c000100900c13054201fc0e8000000100900c1307c0e501c000100900c1507d750b00e80003f5bc040240304c1507e000564041700900c130540e8000040940304c1507c0e01a0000100904c0c0541f1b00e80000400c130541f0b00f03a0000100900f0e04c1507c0e8000040243b04c1507c0e0d60000105c0240304c1545c0e8
  | 8, 1, 15 => 0x10030d8130541f039c00000040240304c151b00e700004024031d41307c8603a0000fc040240304c1507c0f8000042f40904c1507c4403a0001b8040240304c1507c0e8000040240304c1507dfc03a0000100900c130801f038068000000100900c132881f039c000fc0900c130541f1980e8000041700900c130542c03a0000100900c130541f8e40e8000040240304c1507e1b03a0000100904c1507c44d280e8000043bc0900c130541f03a0000100900c130541f1001e8
  | 8, 2, 0 => 0x100304c1f2180f039c00010092d80304c1f2180e8000040240304c190541f03a0000100900c13e941507c0e80003f0100900c130541f19a000000f80fc040240304c1f70000400c130541f5d40f03a000e90040240304c1507c0e80006f0100900c130541f03a000000040241507c2c1100e7000040240304c020546003a0000100900e0104c1507c0e80000900c130541f3a46603a0000000400c130c41507c0e7000040243c00c130541f03a000cdc040240304c1507c0e8
  | 8, 2, 1 => 0x40240304c1f6800e072000013a70240304c1507c0e8000040240304c151b00e07a000000041700900c132180e7000000100900d480801f039c0001009e980304c1507c0e8000000100900c130541f039c00000040240304c153f40e7000041700900c130557503a0000100900c1307c860384380003f0100900c13054fe07e000000040240304c600381c700004025e800c130540e10e000010091d4130541f1100e800004024030ec1307c8603a0000100900c130540e078438
  | 8, 2, 2 => 0x100900ca60541f039c000100900c130540e10081800004024130541f1100e10e0000100900c130541fb4c0e800004024035d81507c2c03a0000240304c1507c6603ad18000040243b04c1507c4403a0000100900c13057a807c0e800000010130541f1100f039c0000004024030f81507c0e70000402403230130547f03a0000100900c1307c6c2180e800004024b604c1507c4403a0000115c0240304c1507c0e800004025e800c130546c03a0000fc040240304c150801f8
  | 8, 2, 3 => 0x42f40900c130547f03a000013aa0240304c1507c0e800004025e800c130541f03a0000100304c1507c0f9400e8000040240304c1507c0e07a0000100900c1307c8603840800004024030541f0b00ed9e0000100904c1507c6c1100e8000040440900c130541f03a0000100900c130541f56c0e800004b280900c1507c2c03a000ea4040240304c15038438000000100900c130558e039c00000041700904c151100e7000040240304d000541f03a0000108b0240304c151800e8
  | 8, 2, 4 => 0x100900c1305598039c000100904c1507c44038408000040259104c1507c4403a0000100900c130541fb040e8000000100900c151fc2c039c000100900c130541f58c0e80000402403870130541f03a000564040240304c1f0381c80000400c135d81507c0f03a0000100900c1347c151800e800004027ab00c130541f03a0000106d024030081507c0e8000040240304c0c0546003a0000108b024032741507c0e800004024036f4130541f03a00001009094030541f0b00e8
  | 8, 2, 5 => 0x3a90100900c130541f03a0000100900c138941507c0e80000422c0904c0c0541f03a000010b20242500c1307c0e800004024031d4130547f03a0000100900c13054600383580000402403eb0130541f03a0000fc0402403230130541f8000041700900c135d81503a0000100900c1307c2c0381c8000000240304c1518066039c00368040240304c2007c0e80015a0100900c1507c2c03a000bd8040240304c1507c0e8000005bc0900c0b0541f039c000100900c130541f03b458
  | 8, 2, 6 => 0x40240304c15eb81f03a0000100900c3b04c151fc0e8000000100304c151fc0f039c00000040240304c4d0540e700004024b600c130547f03a0000100900c130081f2180e8000000100900c1305507039c000100900c13054b11800e8000040245900c130541f03a0000102500c130541f03c0e8000000105c00c13055a0039c000100900c1307c86e2c0e8000000108b0ec130541f039c005bc040240304c2007c0e800004027ad00c130541f03a0000240304c1507da01980e8
  | 8, 2, 7 => 0x4024030541f2182c03a0000100900c130541f0394080000402403ebc130541f03a000000040255304cb107c0e7000041700900c1507c2c03a0000100900c750541f0381e8000540100900c130540e10e0005e0040240304c151800e8000000103300c130541f039c000115e1700900c130540e80000402403474130547f03a0000fc042f40900c130541f800004024030541f0b2c903a0005680400c130541f03c0e800004170090940304c1503a0000100900c130801f03c0e8
  | 8, 2, 8 => 0x40240304c1507cb903a0000fc04024031d4130541f8001590240304c1507c6603a0000100904c1507edc1100e8003b10100900c130541f03a0000240304c1545c1f1980e800004024130301507c0e0d6000150040240304c151b00e8000040240304c1507c0e0ca0000100900c130801f1980e80015a010093fc130541f03a0000100904c020541f1100e80015a0105c0240304c1503a0000003f0100900c1507c2c700004027b000c130541f03a000c14040240304c1507c0e8
  | 8, 2, 9 => 0x402403055f807c2c03a000000040240315c1507c0e7000f80fc040240304c1507e0000015a0240304cfe07c0e7000040240304e350541f03a0000100900c13054601100e8000000100900c136e815039c000108b0240304c1f2180e8000040240304c151fc0e1020000108b0240304c1507c328000041700304c1507c0f03a000ec8040240304c1507c0e80000900c130541f0b06603a000000040241307c440381c7000040240304c159d41f03a0000fc040240304c15cac1f8
  | 8, 2, 10 => 0x1583f0100900c13055c005bc041a80304c1507c0e8000040255300c940541f03a000568040240304cb107c0e8000040240304c151800e07200001009ed00304c1507c0e8000540100900c130541f03a0000fc04024030ec130541f8000040240304c1507f5303a0000100900c8e04c1507c0e8000040265100c130541f03a0000003f0100304c1507c0f70000402403ecc130541f03a0000fc04024b600c130541f80000400c130541f2180f03a000740040240304c151800e8
  | 8, 2, 11 => 0x900c130541f5d46603a0000276500c130541f1980e80003f0100900c130541f1b2000000040240304c5f07c0e7003b50100900c130541f03a0000100900c1347c1f2180e8000040240304c0c07c8603a0000100900e3b04c1507c0e80000422c0904c1507c4403a0000100900c1329c1507c0e80000402403520130540e10e000000040240304c151dc0e7000000fc041700900c13055c00010092b4030541f0b00e8000041700900c130548603a0000fc040240304c1507c438
  | 8, 2, 12 => 0x40240304c020547f03a000000040240304c6507c0e7000040241347c1507c4403a000568040240304c1507c7e8000000100900c640541f039c000100904c0c0541f1100e800004024031e8130541f03a0000100900c1307c860383580000400c130541f03d9903a0000100304c157e01f03c0e80000402403520130546c03a0000000900c1307c861980e7000043540900c130541f03a0000100954c0304c151800e8000000100900c1305557039c000100900c135d81f0381c8
  | 8, 2, 13 => 0x1780100900c1307c8603a00001118024030541f0b00e8000000100900c131fc0e071c000100900d4804c1507c0e800004170092b40304c1503a0000100904c1507c44038358000040240304c1507d9003a000010090940304c1f0381c800004027a000c130541f03a0000100900c1302c151800e80000402403ed8130541f03a0000000904c1507c441980e70000402403230130801f03a000010ad00c130541f03c0e80003f0100900c130541f1020000105c0240304c157e00e8
  | 8, 2, 14 => 0x4027b900c130541f03a0005e004024130541f1100e8001cd0fc040240304c1507e0000118a0240304c1507c0e8000000106d00c020541f039c00010bd0240304c2007c0e80003f0100900ee604c1507e0000fc040240304c15038438003220100900c130541f03a0000100900c020541f0381e80000402413054b107c4403a000ee0040240304c1507c0e80015a0100900c1307c0e0720000100900c1507c2c038068000040272000c130541f03a000013b70240304c1507c0e8
  | 8, 2, 15 => 0x100900c130540e1edc000100900c1307c861100e80000400c130541f03c0e01a000011c90240304c1507c0e8000040240304c15038352de000010097180304c1507c0e8000044600304c1507c0f03a0005bc040240304c8a07c0e80003f0100900c130081507e0000100900c13ee81507c0e8000005e009230130541f039c000240304d760541f1980e80000422c0900c130547f03a0000fc040240304c151b00e8000041b40900c130546003a00000004024030801f0b00e7
  | 8, 3, 0 => 0x40240304c1507f3303a0000242500c130541f1980e8000040240304c1507d6503a0000100900c1347c151fc0e8000041700900c130540e01a0000003f0100900c1307c1c7000040240304c0c0547f03a000011181700900c130540e8000000105900c130541f039c040242500c130301507c0e9000041700900c1307c0e072000740040240304c1f2180e8000040bc0900c130541f03a0000100900e5504c1507c0e8000000100900c13054a0039c000100900c7504c2007c0e8
  | 8, 3, 1 => 0x48840900c130541f03a0005680900c130541f1980e8000040240304c1507c0eef20000100904c1507c4403adb8000040240304c151fc0e0d60000100900c130801f038438001d00100904c1507c4403a0000107c0240304c1507c0e8000000240304c151fc66039c002f4093e80304c1507c0e800004024030ec130801f03a0000100900c1307c86eec0e8003350100900c130541f03a0000000400c130801f03c0e700004024b600c130801f03a0000fc040240304c1507c0e8
  | 8, 3, 2 => 0x40240304c1507de403a0000100900c130557c07c0e8000000100900c132241f039c00010c60240304c150384380100900c130541f0384001a400000040240304c1f21c0e7000040240304c152c47f03a0000100900c137e01f0381c8000040240304c2007c6c03a0000100900c0c0541f0381e80016f0100900c130541f1560000fc0422c0900c130541f8000040240304fbd0541f03a0000100954c0304c1f2180e8000000105c0240304c20039c000100904c1507c440381c8
  | 8, 3, 3 => 0x402403550130546003a0000100900c130541f03ad18001590240304c1507c0e1020001700900c130541f1980e8000040240304c5f0541f03a0000fc040240304d1f0541f8000040240304c2007c0e1020000fc040240304c0c0541f8003710fc040240304c1507e000010092b40304c1f0381c8003bf0100900c130541f03a0005e0040240304c151fc0e8000040240304c0b07c8603a0000100954c130541f1100e800004027be00c130540e10e000d2c040240304c1507c0e8
  | 8, 3, 4 => 0x4024030541f0b00f03a0000106d0240304c1f2180e80000909403230130541f03a00000004024032501507c0e7000043180900c130541f03a0000100304c1507c0f03b7280003f0100900c130541f0d60000100904c0b0541f1100e8002280100900c130541f03a0000000900c130641507c0e700004024033fc130541f03a0005bc04024030541f0b00e8000000fc0900c130541f199c0001009f040304c1507c0e80000900c130541f2186603a0000100900c130541ff000e8
  | 8, 3, 5 => 0x16f0100304c1507c0f03a000011180240304c1f0381c8000040240304c151fc0e0720000240304c157e01f1980e8000040240304e7d0541f03a0000102500c130081507c0e8000040240304c1507c0e8360000100900c130541f6f00e8000000100900c610541f039c0001009ef80304c1507c0e8001d00100900c130547f03a0000100900c13f081507c0e8000040240304c151fc4403a0000fc040240304c152c41f80000900c130541f19b2a03a000564040240304c1507c408
  | 8, 3, 6 => 0x4f100900c130541f03a000564040240304c15038438000042f40304c1507c0e01a0000100900c13055170384380016f0105c0240304c1503a000024ad00c130541f1980e80000402403054fe07c2c03a000000110240304c1507c0e7000041b40904c1507c4403a000000040240304c151800e7000040240304c020801f03a00001009f0c0304c1507c0e8000040240304c1f038060720000100900c1507c2c1980e8000040240311c130541f03a0000fd780100900c130541f8
  | 8, 3, 7 => 0x40240304c15f1c1f03a0000100304c1507c0f1980e8000040240304c1507f7b03a0000100900c13057c607c0e8000041700900c130540f03a0000100900c130541ff140e800000010ef0240304c15039c00564040240304c151b00e8000000100900c9d0541f039c000100900c130542c038438000040240304c1545c6c03a0000100900c13e342007c0e800004024030542007c2c03a0000100900c136681507c0e8000040255300c130547f03a0000000402413030151b00e7
  | 8, 3, 8 => 0x41700900c130546603a0000fc040240304c1507ddb800004f240900c130541f03a0000100900c1307c602180e8000040240304c4d0801f03a0000100900c13057c81b00e800004025e800c130546003a0000100900c1302c151fc0e80000400c13054fe07c0f03a0000100900c1507f250b00e80000900e9304c1507c6603a0000fdd00100900c130541f8000040240304c151b02c03a0000108b0940304c1507c0e8000040240304c151800e07a0000fc040240304c1507c448
  | 8, 3, 9 => 0x900c130541f1980e01a000000040245804c1507c0e70000402403284130541f03a000000040240304c1564c0e7000040240304c1507fcc03a000013cb0240304c1507c0e8001180240304c1507c6603a000010030ec130541f038068000040240304c1507c0ef2a000564040240304c1507c0e8000041700900c13054fe03a0000100304c150801f03c0e8000000100900c1305558039c0082c0400c130541f03c0e80000422c0900c130801f03a0000fc040240304c1507c1c8
  | 8, 3, 10 => 0x4024038b0130541f03a0000106d0240304c151fc0e800004024032301507c2c03a0000100900c1347c2007c0e8000040240304c1507fc803a0000100900c130302007c0e8000040240302c1507c0e07a0000100900c130541f0b00e80003f0100954c0304c1507e0000100954c0304c152c00e8000041700900c130542003a0000100900d5404c1f2180e800004f340900c130541f03a0000100904c1507c601100e8000000100900c132180e10dc000100900c130541f7ac0e8
  | 8, 3, 11 => 0x2e70fc040240304c1507e000000040440900c130540e700004024fa00c130541f03a00000004024031d41507c1e7000000100900c130540e205c000fc040240304c0b0541f8000040240304c2007c0e0d600001009550130541f1100e8000000100904c151100e10dc000100900c130541f7880e8000000240304c2007c66039c00000040240304c154bc0e7000040240304c890541f03a000000040240304c5e07c0e7000000100900c131b086039c000100900c130541f21c0e8
  | 8, 3, 12 => 0x1780100900c130801f03a0008480900c130541f1980e8000000100900c1307c86039c005bc04024a104c1507c0e80016f0100900c1307c0e07200001003230130541f03c0e800004024030d0130541f03a000000040240304c1507c327000092b4031a4130541f03a0000116d0240304c1507c0e8000042f40900c1507c2c03a000000040240304c1f2100e7000040278600c130541f03a00001009d940304c1507c0e8000000100904c151b044039c000242500c130541f038408
  | 8, 3, 13 => 0x402403ad8130540e10e0000100900c130541f5340e800004f400900c130541f03a0000100900c130557c1100e8000000100904c1507c44039c000100900c750541f0b00e80003f0106d0240304c1507e0000100900c130541f89c0e8000040240304c1f03c0e07200000004024b60301507c0e700004027cf00c130541f03a0000100900c135d81503843800004024030569007c2c03a0000105c02403230130540e8000040240304c1507ccd03a0000100900c130541ff380e8
  | 8, 3, 14 => 0x40240304c1507e5003a000010090940304c1503843800004170bd0240304c1503a0000100900c3b0541f0b00e8000040240304c280541f03a0000100304c020541f03806800000010030541f0b00f039c00010092d8030541f0b00e800004025e800c1307c8603a0000100900c7504c152540e8000040240304c1f1980e0720000100900c1307c860381e8000540100900c130546003a0000115c024130541f1100e8000040240304d760546c03a000010bd00c130541f03c0e8
  | 8, 3, 15 => 0x40240304d760541f03a000013d20240304c1507c0e80015a0100900c130540e10e000010090940304c151b00e800000011660240304c15039c000100904c1507c440381e80000400c7504c1507c0f03a000000041700900c150b00e70000402403550130547f03a000012e80240304c1507c0e800004024130541f1115b03a0000100900c130541f03bd18001d00100900c130801f03a0000100900c130541f4340e800004024030541f0b00e10e0000100900c130801f1100e8
  | 8, 4, 0 => 0x40240304c155080e01a0000100954c0304c2007c0e8000040240304c1507c0ed9e000010030ec130541f03c0e80000402403ad8130541f03a000010b600c130541f03c0e80015a0100900c130546c03a000012ca0240304c1507c0e8000041700900c7504c1503a0000100900c131c81507c0e8000000100900c1307c0e001c005bc0900c130541f1980e800004024030541f1b02c03a000010097a0130541f1100e8000040240304fd30541f03a000000040240304c15038b77
  | 8, 4, 1 => 0x100900c8c04c020541f03a400010097dc030541f0b00e80000900c130541f19b6403a0000115e0240304c1507c0e80000402403520130546003a0000105c024030ec130540e8000040242500c130541f03a000000041700304c1503c0e700004170092d80304c1503a000010bd0240304c1507c06800004024030541f0b00e1020040240304c0b0541f038069002870100900c130541f03a0000fc040240304c1507c6080000900c130541f03c6603a0000100304c1507c0f038438
  | 8, 4, 2 => 0x4024032301307c0e07200022c930240304c1507c0e80000900c13054fe07c6603a0000105c0240304c151b00e8001080100900c130541f03a0000100900c1302c2007c0e80003f0100900d5404c1507e0000003f0100900c130544370015a0100900c130541f03a0000100900c1305486038438000040240304c1f2180e502000f50040240304c1507c0e8000040240304c1f0381e002000000040240304c151fc0e70000400c130541f1b00f03a0000105c0240304c15038438
  | 8, 4, 3 => 0x42f40900c133e41f03a0000105c0240304c15038408000000100900c7a04c15039c0001009a180304c1507c0e8000040240304c151fc0e07a0000100900c134d01507c0e8000040240304c1507c0e156000010099680304c2007c0e80000900c130542007c6603a0000100304c1507c0f038408000000fc040240304c151b1c000100900c1317c1f0b00e8000040240304c151b08603a0000100900c1507c2cc100e80000424c0900c130541f03a0000100304c1507f7303c0e8
  | 8, 4, 4 => 0x100900c13054b0039c00000040240304c152a40e7000040240304d3d0541f03a000010bd0240304c1f0381c8000041b40900c130801f03a0000105c0240304c1507c0e8000540100900c1307c8603a0000100900e6304c151b00e8000040240304c1507ec903a0000100900c1307c7f2180e8000040240304c15f581f03a000010097a00304c151fc0e800004024030081507c2c03a0000100900c13055f8038438000560100900c130541f03a00001009f540304c1507c0e8
  | 8, 4, 5 => 0x400c130081507c0f03a0000100900c130541fca80e800004024031d41307c0e072000010ad00c3604c1507c0e800004024ad00c130546c03a00015004024130541f1100e800004024130541f1fc4403a000568040240304c156600e80000900c13c081507c6603a0000100900c130541f8c00e8000000100900c1f0b00e071c000240304c1507ed21980e800004024ad00c130540e10e0000fc040240304c151800e8000000fc040240304c1507dc000100900c13055f81b00e8
  | 8, 4, 6 => 0x100304c1f03c0e071c00010092d80304c1f0381c80000402403e101307c0e0720000100900d5404c153a40e8000040240304c15f5c1f03a0000108b024030541f0b00e8000041700900c130081503a0000100900c13054607900e80003f0100900c130541f07a000544040240304c1507c0e8000040240304c157e01f03a00002403230130541f1980e800004024b600c134501f03a000010091a80304c1507c0e800004a540900c130541f03a0000100900e6304c1507c0e8
  | 8, 4, 7 => 0x105c0240304c0e071c00000040bc0900c130540e7000044600900c130540e10e0000100900d4804c1f2180e80015a0103300c130541f03a0000100900c130541f2680e80000900c130541f19b0103a000010092b40304c1507c0e8000040240304c1f0381c10e0000106d0240304ced07c0e8001590105900c130541f03a0000100900c130541f03bd980000402403f60130541f03a0000100900c3b04c1f0381c8000042f4090d0130541f03a0000fc04025e800c130541f8
  | 8, 4, 8 => 0x10090f0130541f039c00010092b4032981507c0e80000422c0304c1507c0f03a0000100904c1507c446400e8000044600900c130546c03a000000040240304c155940e7000040240304c1f1b00e0720000100900d1f0541f0b00e8000bd0240304c1507c6603a000f68040240304c1507c0e800004024030301507c2c03a000001d00240304c151fc0e7000040240304c150380610e0000100900c1305460f000e8000040240304c2007c6003a000001590240304c1507c407
  | 8, 4, 9 => 0x40240304c1f03840072000024031d4130541f1980e800004aa85c0240304c1503a0000100904c1507c44a340e800004027db00c130541f03a0000108b1700900c130540e8002a70100900c130541f03a0000100900d5404c2007c0e8000000100900c130800e10dc000100900e9304c1507c0e800004024030541f0b28f03a0000100900c1507c2c0383580000402403550133801f03a00001009520130541f1100e8000040240304c151b00e01a0000000900c1507c2c1980e7
  | 8, 4, 10 => 0x40258d00c130541f03a0000000304c1507c0f1980e7000092d80304c1507c6603a0000100900c130541f038068000000100900c13055e4039c000100900c130541ff700e8000000100900c130557c039c00011180240304c1507c0e8000040240304cba0541f03a0000100304d1f0541f03c0e80000400c130301507c0f03a000000040240304c201b00e70000402403054b107c2c03a000568040240315c1507c0e8000540100900c130547f03a000011841700900c130540e8
  | 8, 4, 11 => 0x40240304c1507fde03a0000005c0240304c151980e7000000100900c132f01f039c000240304c1507c6603843800004024ad00c130541f0d60000fc040240304c1f2180e80000400c130541f03c0e0d60000100900c130541f03bdd8000040247504c280541f03a0000100900c130541f039d38000041700900c1347c1503a000000042f40304c1507c06700000010097a0130546c039c00024030ec130541f1980e8000041700900c130301503a0005e004024030541f0b00e8
  | 8, 4, 12 => 0x3f0100900c130541f1fe0005e00400c130541f03c0e8000041700900c13054b103a0000100900c1507c2c6900e80100900c130541f0380607a4000100900c130081f0381c8000040240304c1507c0e1fa0000fc04024130541f1100e800004024032b8130541f03a0000240304c1507c6c1980e80000400c13054b107c0f03a0000105c0240304c15038358000000100900c130801f039c000100900c1307ce92180e80000402403f7c130541f03a000000040240304ce007c0e7
  | 8, 4, 13 => 0x4024036f8130541f03a0000100900c13f801503843800004024030541f0b00e0720005e0041700900c130540e8000040240304c1545c6003a000012120240304c1507c0e80000900c130541f1980e10200074004024030541f0b00e80000402403520130547f03a000011b70240304c1507c0e800004024130541f3a44403a0000100900c1507c2c1100e800000010c60240304c15039c000100900c130541f038ca80003f150040240304c1507e00056404024031841507c0e8
  | 8, 4, 14 => 0x400c130541f1100f03a000000040240304ced07c0e700000000110240304c15039800000093e80304c1507c0e70016f0100900c130540e10e0000100900c13054600b00e800004027e400c130541f03a0000100900c130541f0183580034b0100904c1507c4403a00001009f8c0304c1507c0e800004027e200c130541f03a0000100904c155f01f1100e800004025e800c130801f03a000f84040240304c1507c0e8000040240304c2007c0e07a000564040240304c151800e8
  | 8, 4, 15 => 0x900c130081507c6603a0000fc0402403520130541f800004026b100c130541f03a000000041a80304c1507c0e7001d00105c0240304c1503a0000100900c130541f03b728000040bc0900c130547f03a0000105c0240304c151100e80000400c130541f03c0e0720000100900c130540f038438000000100900c750801f039c000108b0240304c1f0381c80016f0100900c130546c03a0000240304c156381f1980e8001d00100304c1507c0f03a0000100954c030541f0b00e8
  | 8, 5, 0 => 0x4027e600c130541f03a0000115300c130541f03c0e8000040240359c130541f03a0000100900c130541f03be58000040240304d1f07c0e072000000040240304c602180e7000000100900c1313420039c000fc040240304c151fc0e8000040240304c1507f9803a0000100900c130301f0381c8000040240304c151980e10e0000100900c0b0541f0b00e8000041700900c130540e072000368040240304c1507c0e8000040240304c151b00f03a0000100900c13f801507c0e8
  | 8, 5, 1 => 0x40240304c153f86c03a00002403230130541f038408000040240304c151822703a0000100900c1305420038438000041700954c0304c1503a0000100900c1307c0e0d41c8003e70100900c130541f03a0000100900c1307da02180e8001ae0100900c1307c0e0720000000900c1307c660381c7000040240304c151b06603a0000100900c1305460f380e80015901009160130541f03a0000100900c13054fe0384380016f0100900c130541f03a000010092b40304c1555c0e8
  | 8, 5, 2 => 0x8b0240304c1507c6603a0000100900c130541fd900e800004024130541f6804403a000000040240304c1f25c0e70000422c030ec130541f03a0000100900c13054201b00e8000041b40900c1507c2c03a000013e80240304c1507c0e8000000100900c132247f039c000100304c0b0541f03c0e8000040240304c1f21bc503a0000105c0240304c150387b8000040240304c1507c0f03a000564040240304c5e07c0e8000000100904c1518044039c006cc040240304c1507c0e8
  | 8, 5, 3 => 0x40a40900c130546c03a0000100900c135d8151800e80020b0100900c130541f03a000010094fc030ec130540e8000540100900c130801f03a000564040240304c1f2180e8000040255300c132c41f03a0000100900c130801f1fc0e80000402403970130541f03a0005e0040240304c1f0381c8000040240304c1507fe903a0000100900d6704c020540e8000540102500c130541f03a0000100900c130541f1980e8000041700900c1302c1503a000000f80100900c1307c0e7
  | 8, 5, 4 => 0x1590100904c1507c4403a0000106d1700900c130540e8000040240304c155081f03a0000100900c1307c8621c0e800004024130551707c4403a0000100900c8c04c15038438003eb0100900c130541f03a000fa8040240304c1507c0e8000044600900c640541f03a0000100900c1307c860b00e8000040240304c156386603a0000240304d1f0541f1980e8000041b40304c1507c0f03a000011f50240304c1507c0e80000900c130301507c6603a0000fc040240304c1507ce98
  | 8, 5, 5 => 0x100900c8c04c151b00e8001d00100900c1307c0e072000000040240304c1589c0e7000040240304e8e0541f03a0000100900d5404d760540e8000040240304c1507f2503a0000100900c1307c440381c80000900c130541f1980e0d6000000040240304c8a07c0e7
  | 9, 0, 0 => 0x100900c1347c1507c0e80100900c130301507c0e80108b0240304c1507c0e8000040240304c1f0381c70100900c130081507c0e80100900c130541f0384080100900c130541f1b00e8000041700900c130540e70100900c130541f0384380100900c3b04c1507c0e80000400c130541f03c0e7010092d80304c1507c0e80100900c7504c1507c0e800004024030541f0b00e7010bd0240304c1507c0e80100900c8c04c1507c0e8
  | 9, 0, 1 => 0x100900c130541f0381e8000040240304c1507c0e7000040240304c151b00e70100900d5404c1507c0e8000040240304c150384370100900c130541f1800e80106d0240304c1507c0e80100900c1302c1507c0e80100954c0304c1507c0e80100900c130541f0381c8740040240304c1507c0e80100900c130541f1100e85e0040240304c1507c0e80100900c13054b107c0e80100900c130541f0383580000900c130541f1980e7
  | 9, 0, 2 => 0x10090940304c1507c0e80100900c135d81507c0e800004024130541f1100e7000040240304c1f2180e70100900c130541f5d40e80100900c130541f0b00e8564040240304c1507c0e80100900c130551707c0e80100900c130541f6800e8000040240304c151800e70100900c130541f3a40e80fc040240304c1507c0e80100900d4804c1507c0e8150040240304c1507c0e80100900c130541f1fc0e8010097a00304c1507c0e8
  | 9, 0, 3 => 0x100900c130542007c0e80100900c13054fe07c0e80100900c130541f1980e80100900c130541f03c0e85bc040240304c1507c0e8000040240304c2007c0e70100900c130541f038068011180240304c1507c0e8010092b40304c1507c0e80100900c13055f807c0e80003f0100900c130541f70100900c130541f2180e80105c0240304c1507c0e8568040240304c1507c0e8000040240304c151fc0e7
  | 10, 0, 0 => 0x40240304c1507c0e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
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
  | 0, 0 => 0xcdb00000000000000000000000fffff000000000000003f6c0000003c0000000007ffffc00000007ffffffc00ff0007fe007f0ff000fffe600000f03c000001fe000ff000001fffffb4000000000000780000000078000000000
  | 0, 1 => 0xfffff800007ff00000ff807ffffffffffffe0000000000033000000000003fc33000700003c000380000007f3f3e0fe00000000000ff0fe00001fb60000001e000000000000001ffffe003ffffc01fe007e000000007807f866000
  | 0, 2 => 0xf000000000f00f00fc79e0000000000001fffff9b00073c701e0783bfc3c33c5e78e7ef83c0f077fffffe6c00e0fe0781e070f00ff0fe7fffe07fffffffe1fe01e070c00336c00000003fffff3600007e000000007807f87e3cf
  | 0, 3 => 0xcdb665996dcccccacde55c1fc0f03c0e1e000000000073f7c1e0783bc0000000000e78e03c0f077800000000000f000000000f00ff0fc79e39e380f03c1de0000000003ffffe0000000003fc3f800007ed80000007807e07e3cf
  | 0, 4 => 0x664006d0cc000fffe601e000000001e01fe1fcffc0000000000003ffffc0000007ed80000007e67e57efcf00cdb0000000000ff0cc00001fb60000001fffffffbf3ffc001ff801fc00000001f8007800000000780780783cf
  | 0, 5 => 0xcdb7ffff800fffffcdff801e000000001e01fe1e0f3c700001e000383fc003f7e18f80fc3f0fc787f80780c0000cdb00000000fffff0000001f800000001e01fe1e0f3c00001fffffb43fffff37ff7f8003ff003f8000007f3f3
  | 0, 6 => 0x7fe006d0ff000007e000000fffff001fe00000fc3fc001ff801fc00000000007f8003ff003f87f800003f0000000781e000fffff00799fe000ffffffe0000000000000001ffffe00003fc001fe000003fffff687ffff803fc
  | 0, 7 => 0xffffffffffc1fc0f03c0e1e01fe000ff3fcc93fffffffc00000c9ffff8003ffffff87f8007fff3000007fe00000ff000007e00000000000001ffffe000000336c0000000333feb3600007ed80000007fffffe6c00
  | 0, 8 => 0xe00007e4007d0cc000fffe601f800000001e01f81f8f3f83fede0781c3c000000000007ffc00ffc07807ff8000c00cdb665996dc0000000000019b6fff32db9fe00000fc003c000000003c03fc000007ffffc00000000000000000
  | 0, 9 => 0x664006d0cc000fdfc7c0000f0000e0198001fffcc03f6d99665b7f33f2bf7f7fffffc00000078000000000e3020f87e1f10fffffffffe01e000000001f99e01fbf3c0336c00000003ff32b3600000003fffff687f800003f0
  | 0, 10 => 0xe0fe00000000f00ff0fe79e019b6ccb32db9fffffffffffffffe0781c3c0000000007fffffffffc007ffffffffce0fe0781e070f00ff0cc000019b6fffff000000000000000001ffffe0000000001f8000003ffccb687f800003f0
  | 0, 11 => 0x1ff1f87e1f8fffff0ff1f9e39e380f03c1dfe1e19e20007038e1e786383c03cfc5e18066dbfffff6e7ffffe6ffee00007e4007d000000fe7e638000ffc00de1fe001fbfcc00001ffffe003ffffc00007f8003ff003f87f8007fc00
  | 0, 12 => 0xe0fe0781e070f00ff00000000000fffffffe0000000ffc73c701e0783bc03c03c1e7807803c0f0007807f8783ff00f000000000f00f00f000039e380f03c1dfffffffbf3f83f81e0781c3c03fc3f8007f9924cd334919999a990d5
  | 0, 13 => 0x7ffffffffffffffffe01fff003ff01fffffffffff83f81fffffc3fffffff9ff80000332003686600066f22fffff8000012f00000ff80600000f03c0001ffffe00ff3ffffe00000003fc003fe000078c03c0f067f878678bcf
  | 0, 14 => 0x665996d0ccccacde5401fb60000001e01e01e0f3fffffffffffffc03fc3f9ff8fff003ff007fffff800c0c00fdb7ffffedf0000000001c1980f0300e1801981fcfec03c000000003c03c03f9ff8066dbf2fcb6e007f8003fc
  | 0, 15 => 0xcdb00000000ccccacd801fffff0f03c1de000000000003f01e078183c03fc3f1ffff8003ffffff87ffff803fc00cdb7ffffedc000000000000000ffc00da1fe0019bfcb83301e0781c3003fc3f9ff807800000000780780783cf
  | 1, 0 => 0xe00e0781e0700000f00e061c61c7f0fc3e201e1e61d0c00336dfffffb73fc00337f90e78e03c0f077e060460b0a1cfdf0781e0efffffffdf9ffe000003ff01ffe001ff0300336c000000000000000000e18203c0f07780000183cf
  | 1, 1 => 0xfffff8000000000000fe00000000fcbf200199ff400ff383fede0781c3ffffffffffff800000000007f8007fc00ff0007ffffff0fffffffffe39e380000001fe1e19e2f3c73f7c1e0783bff3f3bf7e78066d800000007f80066c00
  | 1, 2 => 0xff0fffffffff0ff0ff0f860019b600000001fffffff0000336d99665b70033033195707803c000387807807f3ffff00000000000fffffff801c1fc00000001e01fe1fc00003ffe007fe03fffffc06060066db32ccb6e0000000000
  | 1, 3 => 0x1fcc4e1b86e2c33cc5cc65401e000000001e01fe1e0fff80001e0781c0003fc3f9ff800003ffffc00787fe003fc00fdb665996dfccffaffffe3ffff0ffff1ffffffe0303000001fffffffffc03c07ff8e60c03c0f0767878678bcf
  | 1, 4 => 0xfffffffffffff00ff0007f9c1fc0f03c0e1e00001fcfcc00c939919bb4f30cd73793000003ffffc007ffffe6ffcff0007fe007f000000fe000380000f03c1c1e1e19e2f3ffc001e0001c03fc003fff98066db32ccb6e6666500328
  | 1, 5 => 0x7ffff80000000ff807f8000ff000fc1e0001fefcfffffffffffffffc003fff9806603fff036e7fff866ffe0000000000000ff00000001fe64900000ffe000006400c0336d99665b733332b3600007ffc00000007ffffe6c00
  | 1, 6 => 0x664006d00000000001fffc0fffc0ffffffe1fffff80001e0781c0000003f9f9800003ffffc00007f8000001f01ff81e070fff00f01ffe39e380f03c1dffffffe2f3c700001e000383c0003c5e18060c3320c36e6660466f2a
  | 1, 7 => 0xe0fe007e1f8f000ff0fe00000000cc800da19800000c83fffffffffffffffffc01fe0e78e03c0f077f800078bc3ff024fffffff03303502061ffffffffffffe00001fcfcfffffffffffffc00003ffff807ed800000007fffffec00
  | 1, 8 => 0xe0ffb781e070f00ff0fe7fe019b6fffffdb9ffffe00ff00306000000003fffff36000e7ef83c0f077f878678bcffffffffffffff00000327fe01e000000001ffffffe0f3fffffe66ffe4bccfffcc86e807ffc00ffc07ff8007fff3
  | 1, 9 => 0x781e000000ff0007f800000fffffffffffffff00000001ffffe0033332801947000ffc00ff8000007ff3f3ff0007fe007f0f0000ff7e7c1fc0fffffe1e00000000000336dffffe0033332b36000066d800000007ffffe0800
  | 1, 10 => 0xcdb19a66923ccccacd9abffffffffffffffffff9b00073c7000000003fffffc4000060c3ff0f36e7ff8666ffe00fdb665996df0000000001fe000ffc00fe1fe0000000383f81e0781c3c00003f8007f87ffffffff87f80787c30
  | 1, 11 => 0xfffff800007ff00fffff81ffe0000f0001c1fe001ff00003c000000003c03fc3f9e7f07fdbfffffef800000000000cdb00000000fffffcd801fffff0000001fffffffff3c03c0199001b7f33c03f7f78066dbfffff6e007f8663fe
  | 1, 12 => 0x1cf1c0000000f000000000001800cc800db9998019bca8000001f87e3c3fffffffff8e7ef83c0f077ffffff8bcf00cdb0000000000cc0cc00000000ccb32da1980019bc8803f018060183c03f03f1f78078c0300c067e078478bcf
  | 1, 13 => 0xcdb665996dcfffffcde5401fff0000001ffffffffffc03c001e07803fc3c33c1e7ff8003c0003f8000007fff31cfdc0781e0eff0ffcfd79fffffffffff00000001ffff00330180601830033033195007ed80000000667e57ec00
  | 1, 14 => 0xff32480000123fffffffffe39e380f03c1dfe1e1982f3800001ff801b43fc003f7f9fffffc0000000007f80000000f00060000cfc0f00f179fc61c70f03ce21e1e181df3383f81e0781c3c03fc331ff00660000000007ffffe6c00
  | 1, 15 => 0xff000078000e0ff000fff8639e3800000001e1e19e200000000000000033000336000e00003c0f070000000000000fdb0781e00ffcfcefdf9ffffff00000001ffffe0000073c701e0783bfc3c3001e60e78e03c0f077ffffffffff
  | 2, 0 => 0xcc0665806dccccc0cde55fe649fffffffe00001ffffc7c07fe07803c003fc007fe00000000003fffffff80003ffcdb7ffffffc0000000001fe1ffffffffe1fe01e030000336d99665b70cccd4c86a806603c0f0306007f8663fe
  | 2, 1 => 0x1cf1c0781e0eff0f0cc1001fffff00000001e1ff9fe003ffffe007ffffc03ffffe078066dbfffff6e7fe6566ffa00c180781e0ccf0f0cc179c39fbefffffdfe000000000073c701e0783bc0000000000f80fc3f0fc787fffffffff
  | 2, 2 => 0x781e000f0f0c0079807e0700c0303e1fe07e1f3c00001ffffe003fc00000000e78003c00077f878078bcffffffffe007f0000000000039e380f03c1dfffe19fbf3ffc001e0001c0000003f9f9807ed80000007e666566c00
  | 2, 3 => 0xffffffffffffff0f0cf179ffe00000000001fe001ff00383fede0781c3f33febfffff00003c0003807f8007fff31f01f87e1f8f000ff0fe7fe39e380f03c1de1e1e61d0c38c38fe1f87c43fffffffff8e78e3ffffc77ffffff8bff
  | 2, 4 => 0x7e4006d0cc000fdfe7c78713c4f13998787386c687c07e1f87e3c3fc03c07ffff8003ff003f8007ff8000cffcdb7fe007f0ffffffffe60000000000001fe0019b0000000199665b400000000007f8003ff003f87f80066c00
  | 2, 5 => 0xcdb6018060cccccacde55ffffffffff0000000000003fc000007fffc003ffffe07ff8003ffffff87f800003f0fffff800007ffff00fff80639e38f0fc3e21e1e19e20c00336dfffffb73c3c3305e7700003ff003e87f8007fff3
  | 2, 6 => 0xe3020f87e1f10000000206039e380f03c1dfffffe0000003f6c1806033f33f2bf7e7fffffffffffff807f87f000ff0007fe007f0ff000cdfe5c79f7f0fc3e21fffff9f0c00000199001b4330003f7f1f07f03c0f0387ff80780c00
  | 2, 7 => 0xcdb7ff996dcffccacdff401e000000001ffffffffffc000000000000003fc3f9ff800003f2f0368667f866ffefffff8000000000000007fe01e300000001fe1e19e2f3c0336dffffe003ffffc01fe0066db00c03060000000000
  | 2, 8 => 0xcdb00000000fffffcc00001fffffc00fe001ffe00fcc03fffff80003ffc00001f80000033ecf8007e7e7003ec00fdb665996dfccffafdfde019b6fffffdb9999959bcab83f801f87fc3ffc03ff801f1871fc3f0f880000000000
  | 2, 9 => 0xcdb781e0000ccffacdff80183000000001e1e19820007c07ffffffffffc03c07ff8e00003c0f0707800078bc3000000781e000fffff0000000000cc800da00000198c8803ffe007fe03c03ffffe07fe7fe3fcff3f7f87fe7fbff
  | 2, 10 => 0xcdb665996dccc000cde44019b60f03c001f9f9d9bf33fcc939966448f33328c994f07fdbf2fcbefe67fd7fffffff1c7fe1e7fffff0cffffe019b6fffffdb999ff59bffbffffe00001fffffffffffffffffc00003fffffff803fc
  | 2, 11 => 0xff00019a00120000000000039fbefffffdffffffffbffffffff99665b70000000000007fffffffc07fffff803fc00000001ff80000fff00019fffff0f03c1dfffffffff3ffffffffffffffffffffe000066d8000036e0000066c02
  | 2, 12 => 0xcdb7e5f96dcccffacdffdfe649fffff247ffffe64ff7fcc920000048c00000c800f1871fc3f0f880606106420000007ffff80000000007f9fe00033400241fe001fffcc0336c1e078333fffff37e70ff8fc3c0f077fff87f8fcf
  | 2, 13 => 0xffffff81e070ffffffffffe00000cc800da1fffffffffffc001ff801fc3ffffffff98066db00c036e0066066f2a000007f9fe000f0ffc007f9fffff00000001fffffff00c73f7c1e0783bf3332b36000066db32003686666566f22
  | 2, 14 => 0xe0fe0781e070000ff0fe7fe39fbecfb3edfff9f9dfbfbc03060180603330302305850066dbfffff6e7ffffe6ffc000007fe00000ff000cdfe0019b6cff3fdf9999959bcabfcc93ffffe003ffffcc9fe000003fffffffe600066fff
  | 2, 15 => 0xcdb00000000ccccacd800019b60c030db9818119bc280336d996640033332b3794007fff32fff6fe67ffe6f2e00fff80000000ccfffcd80039e380f03c1dfffffffff3c0336dffe65ff33332b37fdffffffff003f87ffffffff3
  | 3, 0 => 0x1f01ffffffff0ff00f0186000000fffffda1980019bc880336df97e5b73fffff37ff7fe6dbffffffe7fffffffffff32019a6012333330321abfffff000001de00001ff00ffcc926098248c0c0c4c8088e78e03c0f077f878678bff
  | 3, 1 => 0xe3fe3f87e1f1f00ff0fe7fe019b6ffffffff999959bfffffc701e0783bfffc33ffe780000000003680000066c0200f007800000f00f00f07ffc1ff6ffffffbffffffffffc0336d99665b730302305850066d8320c8686666566c00
  | 3, 2 => 0x1f01f87e1f8f0ff00f01800019b6fcbf2db9999959bca80336df97e5b7000000000000000000000007f80780c00ff324ffffffff33335327fe00000ffffffe1ffffe00fff83fffe07ffc3c03ffff9ff807f0000f0007807f80000c
  | 3, 3 => 0xe0fe0781e070f00ff0fe7f801e000000001e00001e0f0c00000180003033000337817fffffffffffffffff80000fff1c00000000fffffff801fffff0f03cfffe1e19fff3c73c70000003bc00003c4018066d8300c0666666566f0a
  | 3, 4 => 0x1ff1f87e1f8ff0000000000019b6fcff3db99f9f79bcebffffffffffc3c0000000000f80003f000787f80000c00000007e4006d0cc000cdfe4380380f03c1c1e001802003ffffe1f87fffffc03ffe0180000332cc8006666500328
  | 3, 5 => 0x7e5f9000fffff007f9fffff0f03c1dffffffff003800000000000000003f8007f8003ffffff87f8007ffff000000000000000f00f079e39e380f03c1df81811820000000000000003fffffffff807fff32fff6fe666566f2a
  | 3, 6 => 0xe0fe0781e070fffffffe7fffe649fffffffe0000000003fc001ff801fc3fc003c5f9fffffc00000007ffffffc00ffffff81e070ffffffff801fffff0f03c1dfe1e19e2f3ffc001ffffe483ffffcc9fe807fff32fff6f807ff8000c
  | 3, 7 => 0xffffff81e070f00ff0fe7ffc1fc0fffffe1e01fe1fcffffffffe0781ffc03fc3fffff07f000000387800007f003ff000000007f0ff000ff806019b6cfb3edb9f9f9d9bfbb80381e0781c00000000000007ffc00ffc07e67ffe6c0c
  | 3, 8 => 0x1f00481a06820330050000000000ccb32001ffffe00ca00336d99665b73fffffff950066db3fcff6e7fe67e6f2afffff80000123fffffff80200036cc832da1980159bc8b83f81e078003c03fc3f9ff8078000000007f878678bcf
  | 3, 9 => 0x1cfdf0781e0ef0000000000019b6ffffffffffffffffff83f81e0781c3fffffffffffffffc00000007ffffe6c0000cdb7ff9f6dcfffcecdffc00000cf83cda1f9e199bfbb83f8000000003ffffff8000066db32ccb6e667fd7ffff
  | 3, 10 => 0xe0fe06018060f00ff0fe7de00000cc800da1999959bca87fc7e1f87e3fffc03c06000066dbff000007fe6566ff0ff32499a6692300000000003fe3f0fc3f1ffe1e19e2f3fffc926699a4bccfcd7c9efffffff32ccb6e7fffffff2a
  | 3, 11 => 0xcdb00000000fffffff800019b6fffffda1fffff9bff87c07e1f87e3c3fc03c00007ffffc000000019fff990000000000000000ccccacde5400000fffff001fffe000ff3ffffffffffffffc00001f8700703c3f0f800787987030
  | 3, 12 => 0xcdb7fe006d0fffffcdfe5fe000ffc00241fe00064fc47c3fe1fffe3c3fc3fc06007f8000cd0009019800190d100cdb7ffffffffffffcdfffc6041304c12000606204043fcc926018040ccccd4c86afe0003fe003f87e0007fff3
  | 3, 13 => 0xc187ffffedcfffffcdffc00000fffffffe00001ffffc0336d997ffb7333fff37970e78e03c0f077ffffff8bff000000000000000fff00019ffffffcbf2fbe00000000038c38fe1f87c40003c038187fe6dbffccbfe7fe657fffb
  | 3, 14 => 0xff01fffe1fff0ff00ffffe6019b6ffbfedb9f9ffd9bffb83f81fffffc3fffffc01fe007edb32ccb6f80780783cfff32499a6692333000321a201fffccb32db999fff9bcabfcc9266800480cccd4c8688066dbf2ccb6e6666566ffa
  | 3, 15 => 0x1c01c07e1f8e0ff00f01000019b6cfb3edb9fffff9bfbbfcc920000048ccccd4c86a81801c0300c0807801804001cf1c0781e0eff0f0cfff9e39e380f03c1dfe1ff9feffc0336d99665b700000336017ffffffffffffe666566f2a
  | 4, 0 => 0xfff87fff8ff00fff0001800000fffffffe0000000ff3fc001ff87ffc3fc03ffff9807edbfffff6fffffffefffe0ffb00000000fffffff80000000f03c000001fe1e0ffff3ff01e0783bfc3ff3fde78ffffc0dffc1799fff8000c
  | 4, 1 => 0x1cf1c0781e0effff0cffffe019b6ccb32db999fff9bcbbfff81fff81ffc000000000000003ffffc787ffff803fcfffff800007fffffffff806019b6fffffdb9fffffffffffc00000000000cc000c8007f8003ff003f819800193f3
  | 4, 2 => 0x7ffff800fffff0065000000fffc0001ffffe00ff003fff997ffb7ffffffffffff9924000000000000000001ff1f8781e0fff0f0cf1f9e00000ffffffffffffe00ffc0336c00000003ffffffffff078000000007807807f3cf
  | 4, 3 => 0xcdb665996dcffccaffff7fe049334cd2406606a040400336c000000033000336000e78e3fcff077f87fe78bfffffff8000000000000ff801c1fc7f03c3e1e01fe7fcffc0000000000000cccd4c86a807fff32fff6f8000000000
  | 4, 4 => 0xff32480000000333353200000000fffff001ffffe00ff383f81e078000003fc3f9fe0e7ef800000007fffffec00ff0007fe00700ff000fffe7c61c700000e20000001d00003c01ffffe03ffffffc1ffffff0000000007ffffffc00
  | 4, 5 => 0xe3000787e1f100f0f30e860019b6ccb32db9f9f9dfbfbffc001fe001f83fc003fff9ffff03fff03ff807f87f3ff0000067c006d0fc000cdfc401e00f03c001e01fe000ff3fcc920019a48c00cd4c802ffffffc0f00007ffffffffc
  | 4, 6 => 0xcdb665996dcfffffcdffc39e380fc3f1dfffe1fe2f3c00001e00000000000001f80066dbf3fcfee6666566f3a000007ffff800fffff007980000000000001999959b00073ffe1e0783bfc3fffc5e7807ffffffffff807ff803ff
  | 4, 7 => 0xfffffe7d9f6ff0000000000019b6f03c0c19fffff9bff87fc721e87a3bfcfc37c5e78066dbfffff6e7e7e766feeffffffffffffff0ffcff7fe01fb6fcbf2dbf99ff5fbffc00000000000003c3cc3a180066db32ccb6e006006030a
  | 4, 8 => 0xe0fc07818070f00fc0fe7fe019b6fffffdb9fffff82ffbffffe00000003ffc33fe00700003c0f0387800007f3ff00cdb7ffffe0cfffffcdffdfe000fffc0fe1fe001fffcf80001fffffc03ffffff9ff80000332003687f8007fff3
  | 4, 9 => 0x1c0000781e0eff0000f179fc1fc0f0fc3e3e01fe1fcffc000019f67c003ffffc01f60066d8000036e6666566c02e0fe0781e070f00ff0fe7fe01ffffffff01e01ffe00033fcc926699a48cc0c10c062ff800000003f87f8007fff3
  | 4, 10 => 0x1cf1c0781e0ef000000079e019b6ccb32db80199400023f3ff000000003c3ff3fc00000003ffffc007ffff803f01cf1c0781e0eff0ffff179e01fbeccb3edbf99f9d9bcbbfffffff801ffffc003fff9ff800000003f8000007fc03
  | 4, 11 => 0xfffff800007ff00000ff806019b6ccb32db999995ffcac73ffe1e0783bfc3c33c5e78e0003ff000707f80078bf3e0fe0781e070f00ff0fe7ffffe00ffc00fffffe01ffffc0336d9f67dbff3332b37f7800000000000000000003ff
  | 4, 12 => 0xff00000000000fffff00001ffffff0fc3ffe00001ff0cc7c0001f87e3c3fc03c06000f80fc3f0fc787f80000c00e0fe07e5e07dfccff0ffffe01ff6003f201e01ff40003073c71ffffe3bc00000000000000332003686600066c00
  | 4, 13 => 0x1ffff87e1f8ffff00f01801ff9b600000001fffffff0007c07e000003c00000006000066d8000036e000000000000cdb665996dcfffff0000001830cc830db9980019bc8b80001e0781c0003fc001fe007fff32ccb6fe666566f2a
  | 4, 14 => 0xfffff8000070f00000ff807c61c7f0fc3e20000001d0c3ffffe00000003c3c33c40071871fc3f0f88078798003000cdb0000000000000cd801c79f7f0fc3e219f9f79f0c3fcc926699a000cccd4c86a007ffc00ffc07807ff803ff
  | 4, 15 => 0xff00000000000ff000fff87c1ffff03c0e1e01ffffcfff83f81e0001c0003fc3f9f9fffffffffffffff8007fc0000cdb7ffffedcfffffcde5400000fffffe21ffffe00ff3fc0000000048000000c800f1871fc3f0f880780007430
  | 5, 0 => 0x7ffff800fffffffffe0000000000001ffffe00ff00000000000003ffffc01e6718107c3f0f88018188103000000664006d0ff000cde45ffffffffffffe0000000003ffffe0000003fffffffe00707f03c0f0387807f87f3f3
  | 5, 1 => 0x1b064190d0cc00a0180039fff0f3ff1dfe1fffe2f3c03c700007803c03c300006007ffffffff6ffffffe6ffe00fff8001e00f00fff00018019b600332019999959b02003fffffffffff33fff37ffff9924cd33491ffffffffff
  | 5, 2 => 0xe0ffff81e070f00ff0fe7fe3e03f0f03c1c1fe01e03003fffffffffe003ffffc01fe0e78f83e0f87ffe78778fcfe0fe07fffffff00ff0fe7fe019b6cfb3edb80000000003ffc71fffffffc0000000000fe6ff3fcff7e7fe67e6f2a
  | 5, 3 => 0x7ffff800fffff01ff800000fffff001ffffe00ff3fc0019f001bc3fc003fff18e78e03c0f077f87fe78bcf00cdfe659fedcccccfcde55c1fc0f03c0e1e01ffffcffc7fc701f8783ffffc33c7e78066dbffccb6e6666566f2a
  | 5, 4 => 0xfffff8781e000ffffffff99c1e00f03c0e1e01fe1fcffc00001ffffe003ff32801fc000003fffff6e00000003fe00000001ff800fffff00019fe649fffff247ffffe00ff073f7c00000003f3f3bf6000066dbfffcb6e7fffd66ffe
  | 5, 5 => 0x1cf1c0781e0efc0000c160400000fffff001ffffe00fff8336df9665f733332bfffdff992400000918000000000000007f9fe000fffff007f9ffffffffffffffffff9bff8000001f87e3c0000000000007800000000780780003cc
  | 5, 6 => 0xcdb7ffff8ccfffffcdffdc1ff6fcbf2fbe01fe1fcffc0336c00000003f3f3b360000000000000007fffffffcffffffffffffff0000000001fffff00000ffe00001ffffffc001fff81fc3fffc3fffffffffffffffff8000000030
  | 5, 7 => 0x1f01c07e1e0f0ff00c0180000000fffffffe0000000fcc7c07e1f87e3c3fc03ffe0180000332ccb6e000000032affffffffe07ff0000000001fffff0000025e000006400473c701e0783bff3f3bf7f78f80fc3f0fc787ffff80c0c
  | 5, 8 => 0xffff87fff1f00fff00079c01c6f0bc2e20181e41d0c003ffe0078003c03ffc00067f9927ffffc918000000000000007fffffff00000007fe019b6fffffdb9999959bff80038e00786000003cc00007f8003ff003f87f8007ffc3
  | 5, 9 => 0xfffff99bff92f0000000000019b6fff32db9fffff9bfe80000199001b43fffff3791007fdb32fcb6fe67fd66f2e1cf1c07e1f8fff0f0cf179e3e03ffffff1e1ffffe03ff0000001f87e003fc03c00007ffffc00000007ffffff000
  | 5, 10 => 0x7ffffff000000007fffe6083340c2466660864357fcc926699a48c00cc0c86a8066dbf2fcbefe666566fff00fff8000000f0000000001ffffffffffffe0000000ffc00001fffffffc0000000007ffffc00003ff800007f003
  | 5, 11 => 0xfffe07fffffff000000000039e380f03c1dfffe1fe3f3ffffff99665fff3332bff95fffffffffffff807ff8000c00fff801ff80f0000000000019b6fffffdb9fffff9b000000006699a48c00000006a8e78e03c0f077f9f9ef9bdf
  | 5, 12 => 0xff0007fe007f0fffffffffe0000000000001fe001fffcc00001ff801b400000000007f8003ff003f87f8007fff31cf1c0781e0ef00000f1007fffff00000001fffffff03003c600000003f03c23c5e7ff8003ff003f87f8007f3f3
  | 5, 13 => 0xfffff80000000ffccaff800019b6fffffffe0000000003ffffe007fe4bc03ffcc806f07803c000387800007f3f31cf1c0781e0ef00f0c00018019b6fffffdb9fffff9bffbffffe00000003fffffc40000000000000007ffffffc00
  | 5, 14 => 0xcdb665996dcccffacde55fffffffc00fe1fffffff00003c700007803c03c33c1e78000fc000fc000000780000ff0007fe007f0ff000fffffc0000f0000e0001e01fcffc00001ff801fc33000337f9fffffc0000000667fd7fc00
  | 5, 15 => 0xcdb665997ffccccacde56019b6ccb32db9999959bca803ffffffffffc0000001ff8e78e03c0f077fff8678bcfff32499a6692300000321aa019b6fffffffe0000000ffc0336dffffffff3332b37950066db32ccb6e67e7de7f3a
  | 6, 0 => 0xff32499a669233333532000019b600000019999959bc2bffffe1f87e3c3ffffffe000f80fc00000007f80780c00ff32481a06923330053200239e38ffffffffe1e19e2ffc000001e0783bc0000001e7fffffc00000007fff87fc00
  | 6, 1 => 0xfff8000000f00fff00019c0000ffc00e01fe001fcfcfffffe00000003ffffffe00707f03c0f0387807f8783ff000007ffff800fff0c007f9fffffffc3cffe000000000383f81e0781c3c03fc3f9ffff8003ff003f87f807ffff3
  | 6, 2 => 0xff32481806023333353218a019b6ccb32db9ff9959bca803ffe007fe03c03ffc0006000003ff0f0007ffff803fcfffffff9fe7ef000000000039e38000001de01e01e2f3c0336c0000000333feb36000067df32fcf6e6667de6f2a
  | 6, 3 => 0xff0fffffffff000000000000000000000001fffffffffffc001ff801fc3fc003fff87f8003ff003f87f8007ff2200cdb00000000ffccacd801fe6490000024600001ff00ffffffffffffc00000000000066d8300c0666666566c00
  | 6, 4 => 0xfffe0781e070fffff0fffffc1fc0f03c0e1e01fe1fffffffffffffffffffc03c06000066dbfffff6e7ffffe63fe00cdb664006dccc000cde45fffff0f0001c1ffffffff0f8c38fe1f87c403c3cc3a007fffffff003f87f8007fff3
  | 6, 5 => 0xe0fe06018060c00ff0fe655fe1ff0fc3ffe1fe01e1f00000001e1f87c400000000187f8003ff000707f8007fff30000000000000f0f0cf179e00000f03c0e1e0000000ffffffffffffe003ffffffe000066db32ccb6e6666566fff
  | 6, 6 => 0xffffffffffedcfffffffffdfe000ffc00fe198001fffcffffffe0001c03ffffffff9800003ff003686600066f2200000001ff80f0000000019fffc0fffc0ffffe001fffcc03c601806033c03c03c1e7f07f03c000387807f87f3ff
  | 6, 7 => 0xfffff87e1ffff00000ff807c1fc0f03c0e1e0000000fc380381e0781c0003fc3f9fffe78e3fc0f3f7f87867fbffff00078000700ff000ff801fe000fc800fa1fe001fffcc000000000000000003fe018066db32ccb6e7fe67e6f2a
  | 6, 8 => 0xffffffffff8ef0000000000019b600000001999940000073f7d9f67dbfc000000000000003ffffc00667fd003fc0000060000600cc000cde45fffff00000ffe00001ff00003ffe007fe03c03ffc00000066db32ccb6e6600500c00
  | 6, 9 => 0xcdb7ff996dc0000000001c1fc0f03c0e1e01fe1fcf3ffc001ff801fc3fc003fff98066db32ccb6e000000032afffff801ff80ffffffff81801fff0000000001ffe000038c381e1f81c403c3c03a1800000332ccb6e6600066f2a
  | 6, 10 => 0x1cf1f8781f8eff0f0ff179e3fe3f0fc3f1fffffffffffc0336c180603300000000007ffffc00000007f8000000000324800668030033500009fe000fffff001fffffffff000001e0780003ffffc00007f992400000007ffff99000
  | 6, 11 => 0xff0007fe1fff0ff000fffe600000fffffffe01ffe00ffc000000000000003fc000000e78e03c0f077f80060080000000787e1f10fffffffffe39e380f03c1dfe1e19e2f3ffc001fff87fc3fc003fff9ff8003ff003f87f8007fff3
  | 6, 12 => 0x1f01f87e1f8f00000000001c61c7f03c0e001e1e61d0c3fc001fffffffffc003ffff800003ff003f800000003f3e0fe0781e070f00f00fe7fe019b6cfb3edb9e1e1800f3003c001e0783bc03c03c1e78066d800cc8060066500008
  | 6, 13 => 0xe0fe0781e070f00cc0fe7f7fe649334cd2466666a0035383f81e0781c3c03fc3f995006603fffff6e7ffffe6ffeff324800000000000032001fe000334cd2406666a643540336d997ffb7f3332b37970066d800000006666566f2a
  | 6, 14 => 0x7ff99000ffcca007f1c7fc7f03c0e3e01fe1fdffc03ffe007fe03c03fc000067f992400000007ffffffc00fffffffffffff00000ff807fffff00000ffe0000000003ffffe00000003fffffffff80000000003ff8000000003
  | 6, 15 => 0x7ffff800f0f0c0079839fbeccb32db9f9f9dfbca873c71ffffe3bfffffc01fe0e7efb3ecfb7fe666566f2afffffffffffffccccacd80039e38cf83cdfff9e19fbfbf83fed99665b7333febff957f8027ff037f87f802ffff3
  | 7, 0 => 0xfff1c7fe1e7ff0000000001ff9b6ffc00fe1ff995fffcfffc71ffffffffffffffffffe7fe3fcff3f7807f87f3fffffffe7d9f6ffffffffffdffffffffffffffe1e19e200073c719f67c3bff3f3bc5f7ffffe3ffff3ffffffe7ffff
  | 7, 1 => 0xffffffffffffffcfcefdfde39e38fffff1dfe1e19e2f3fffffffffffffc03c03c1e7ffffffff000007ffffffff0e30e3800000000f0f30e801c1ff0fc3f0f9f81ff1fefffffc71ff801fc3ffc33fff9ffe6dbffccbfe0000000000
  | 7, 2 => 0x7fe00000fffff007e1fffbefff3effffff9dfffff83f81e0781c3c03c03c1e7ff8003ff003f86600066f22e0fe07f9fe70ff0ffcfe7fe386080300c046606086031473c71ff8783bfffc33c5ff800003ff000000000000000
  | 7, 3 => 0xe0fe07ffe070fffff0fe7fffffffffffffff99ff5fffff83f81e0781c3c033033195700003c0003800000000000fffffffe1e7fffffffffffffffffcc800da1fffffffc8bffffffff81ffffffffffff800003c3f0c000787980030
  | 7, 4 => 0xe0fe07ffff800ffffffe7f9ff830ffc30ff9ff811fffec700019f001bc3f0003f7f1ffffffffffc77ffffffffffffffffffffffffffffffffffffffffffffffffffffffcff3ffdff7fdffff3ffbfffffff8e3ff0f3ffff8007fff3
  | 7, 5 => 0xff000664006d0ff000ffe45fffffffffffffe1e1800f33fff8000000003fffc3fe00707fd80000000667fd7fc00ffcdb665996dcffccaffe55f9ff8ffffffdfffffffeffffffff99665b73ffffffe007f8003ff003f87800078bc3
  | 7, 6 => 0xfffffffffffffffffff17ffc1fc0fcbf2e1f99ff5fcfffffffe18060333fffffff857ff8e000000007ff867fc00fcfe07f9e07eff0ff0ff7ffffffffff32ff9ffffffffefffffff97e5f7fffffffffffffffffffffffffe657fffb
  | 7, 7 => 0xffffffffffff0ffffffffffff9b6fff32ff9fe001fffcfffc71ff879fffc3c33c5e7f07fdbf2fcbef8000000000000c3605816100c0c20c840399b6cfb32df9f9995fbfac00001fff80003fffc001fe7ffffffffffffffffffff2a
  | 7, 8 => 0xe0ffb7e5f97dfccccacde55fffffffffffffe0001e2f0f8c001e1801c403c0003a187fff03fffffffffffffffffff0007fe1e7f0fff0cffffff9ff8ff3fcfdfe1e19e2f3ffffffffffffffffc33fffff01900c03008180198190d5
  | 7, 9 => 0xfffe07fe007f0ffff0fffe600000334cd0006666a0035003061ffffe333fffff05ff7ffffffffffffe060460b0a1cf1c7ffff800ffffff17f80000000000000000000000003301fffff833fffff31ff7ffffffffffffe600066f22
  | 7, 10 => 0xffcdb7ff997fcccccacde55fffffccb32db9999959bcabffffffffffffffffc3ffffffffffffffffffffffffffc1cfdc6799e6eff0fccfd7de38000fffff1c1fffffe2fff83f80000000000000000007fffffffffffffffffff3ff
  | 7, 11 => 0xff0007fe00000ff000fffe1ffffffffffffe0198198cabfc000000000000000000007ffffc00000006666566c00ff0007ff997f0ffccaffff7fffffff3fcfdffffffffffff3ff1fe7f9fbc0000000007e7fe3c0f0387f87fe7fbff
  | 7, 12 => 0xfffffffffff0fffffffffffff9b600000001ff995ff00000001e0780000000000000000003ff0f0007ff86003fcffcc07ff807fcffcc0ffff7ffff6ffff2fffffff5ffffffffff80601833fffffff950e7efb3ecfb7ff878678bcf
  | 7, 13 => 0xfffffffffffffffffffff9ffffffccb32001fffffffca3fffffffffffff3332801947ffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7effd5755c90aaaaf898012556dfffff0155555e00a31b7f6dbb6edffe22a2aa747fffffeabaae487ffffffd70ff5497fe007f5ff550fffe701540f53d4014abfe0acff2dfbfffffffb7aaaabe274724780154551b7805005028f
  | 0, 1 => 0x6d549000007f500000a9807fffffffffffff5555f53a3e83b814050100157fc378b8742a03d4003b2aaaa87f3f3e8fe05014040055ff0fe2e1fffffffffffff5555f53a3e4aadbffffe02bffffd59fe747f03d4f53b7aaff87f3ff
  | 0, 2 => 0xe8f407a8aa76f55f50fe7ff6fdffaaeab921fffffbf5c173c70be2f8fbfc3c33c5e7fffffffffffffffffffffffe8fe07a9ea76f55ff0fe7fe2e03f0ac2b1215401e03002dfbff55d57243fffff7eb8747f03d4f53b7aaff87f3ff
  | 0, 3 => 0x25cdb665996dcccccacde55d1fc0f53d4ede0154150a3fffffffffffffeaaabea747ae78e17c5f1f7d050650a8fe8fe07a9ea76f55ff0fe7fffffffffffffff5555f53a3ffffff55d57243ffffffeb836fedb76ddbffee7e57efef
  | 0, 4 => 0x6d5496ec007f5dd550fffe691e00551546deabea1ecffe4aadb55d56003ffffd58b836fedb76ddbffee7e57efefb7effd5755c90fffffdfae1ffffffffffffffffffffffffd525ff801fd7fd543fff9a4780154551b7a8780783cf
  | 0, 5 => 0xb7efffffffc9afffffdfff991f40f53d46deabfe1ecffffd525ff801fd7fd543fff98b80fc2b0ac485500780c00b7effd5755c90fffffdfae1d1fc0f53d4edeabfe1fcffedfbfffffffb7bfffff7fff7faa4bff003faffaa87fff3
  | 0, 6 => 0xb74497fe006d4ff550dffe52556dfffff015ffffeacff3fd525ff801fd6a8002a741ffaa4bff003faffaa87fff392ab6fffff80afffff567f9fffffffffffff5555f53a3e4aadbffffe02bffffd59fe5bf7fffffff6f7ffffefffe
  | 0, 7 => 0x55550562e1d1fc0f53d4edeabfe1fcffd20400aa2a8dbc000008147fffffffffffffffffffffff920007fe00000ff550567e16fdffaaeab921fffffbf5c2dfbff55d57243fffff7eb87ffffffffffffffffffffff
  | 0, 8 => 0xed5497ec007f5dd550fffe6d1f80d5354edea9f81f8fbfffffffffffffeaaabea7478055b400ffc05005578000c25cdb665996dc8888a89c156f9b6fff32db9ffbb5bffeb23e81ea7a8dbd57fc3d9fffffffeabaae4855557d4c00
  | 0, 9 => 0xed5497ec007f5dd550fffe7daa92fd800febbaaa1fffcdb7f6dbb6edfff73f2bf7f7fffffffffffffd5557d4e8f000000000000055550562e0dbe92dd954fffb9e81fbfbedfbff55d57243fffff7eb85bf7fffffff6f7ffffefffe
  | 0, 10 => 0xe8fe07a9ea76f55ff0fe7fe4b9b6ccb32db9bbbb5bfdebffffffffffffeaaabea747ffffffffffe4d7ffffffffce8fe07a9ea76f55ff0fe7ff6fdfffffff9355555f13a324aadbffffe02bffffd59fe5be6dbffccb6e7feed6fffa
  | 0, 11 => 0x5ff1fafebfbfffaf0ff1f9eb9e385f17c7dfe1e19e2f3d716aabe506f97c168fc5e1dbf7fffffff6f7ffffefffeed5497ec007f5dd550fffe7fea92ffc00febfeaa1fffce4aadbffffe02bffffd59fe7faa4bff003faffaa87fff3
  | 0, 12 => 0xe8fe07a9ea76f55ff0fe7fe00000551546de0000000a3d73c70be2f8fbfc3c33c5e7e47d03d4f51b7aaff87b3ff48f002a8aa36f50f00f079ffffffffffffffffffffffffa3f81ea7a9dbd57fc3f9ffed1924cd334919999a990d5
  | 0, 13 => 0x2a8aa36f55550567fe0156d003ff014abffeac5f3ebfdbfffffdbfffffff9ff92a24b320036a6622066f22481000000012100000200032556dfffff015ffffeacff3fffff55d57243ffffffeb82e78e17c5f1f7f878678bcf
  | 0, 14 => 0x25cdb665996dcccccacde54dbfb6ddb76fffb1f15f3f3fffffffffffffffffffffff8bd5482bf504d5555000c0cfffffffffffffaaaafa9d1fd1b80f5310edaabba1fcfed23c00aa2a8dbd57d43d9ffd2f7dbf6fdb6f6effd6fffe
  | 0, 15 => 0x25cdb44511490ccccacda41fffffffffffff5555f53a3fa3f81ea7a9dbd57fc3f9fffffffffffffffffffffffffb7efffffffedeaaaaf89d1d6e892ffc00da9feaa1bffcba3f81ea7a9dbd57fc3f9ffe47803d4551b7aafa87b3ff
  | 1, 0 => 0xa00e050140400050f00e061461c7a0e838201e1e61d0c2dfbfffffffb7bfffff7fff2e78e17c5f1f7f070670b8fffffffffffffffffffffffffea92aad54935feaa1ff5f09736d114452422222a260024080154551b7800001028f
  | 1, 1 => 0xfffffd5755c90fffffffae101564fdbf6015bbff4acff3ffffffffffffffffffffffffaa4aab002487faa87fd70ffffffffffffffffffffffeb9e385f17c7dfe1e19e2f3df7f7dbf6fdffff3f3bf7f7dbf7feabaae487ffffefd70
  | 1, 2 => 0xb70ffd5755c90af0ff0f8616fdffaaeab921fffffbf5c09736d99665b733332b3795747a03d4553b7aafa87f3fffffffd5755c90fffffffae1d1fc0f53d4edeabfe1fcffc02ada007fe02802abc00065bf7ffbbeef6e55557c4e0a
  | 1, 3 => 0x32cc4e338ce4c66cc5cc65491e00551546deabea1ecfffa3f81ea7a9dbd57fc3f9ffc955b7ffffc057ffffab3fc6dfdb6edbb7ffddfdaffffe2f57f0afff1355555e0303000000aa2a8dbc000000147ae78e17c5f1f7f878678bcf
  | 1, 4 => 0xfffffffffffffffffffffffd1fc0f53d4edeabfe1fcffc959b79919bb5b3199737935bf7ffffffe4d7ffffefffcff5497fe007f5ff550fffe6b9e385f17c7dfe1e19e2f3ffd525ff801fd7fd543fff992e6db32ccb6e6666566f2a
  | 1, 5 => 0x92ab6fffff80aaaaaf00519f8a90ff000fcbeaaa1fefcfffffffffffffffffffffffdbf74bfff536f7fff86fffe9200055600000ff550562e090200000006ca000004000c9736d99665b733332b37955bf7feabaae487ffffefd70
  | 1, 6 => 0x25449664006d48800089c05fffd2fffd4ffffffe1fffffa3f81ea7a9dbd57fc3f9ffc955b7ffffc057ffffab3fc1701fafebfbffaa00f01d1fbdf7dfffff7dffffffeeffd71420be000f97c1403c5e192e2cb324c36e6662466f2a
  | 1, 7 => 0xe8fe05014040055ff0fe2e04a892cc800da9988819bc8bffffffffffffffffffffffae78e17c5f1f7f878678bcf92024912448002303502021ffffffffffffffffffffffdb5524aa2a9ffc00002a747fffffeabaae487ffffffd70
  | 1, 8 => 0xfffffffffffffffffffffff6fdfffffffdbdfffffbfffadfbff55d57243fffff7eb87fffffffffffffd7d7fcfcf481002a8aa36f000002051fb5f6dfffff6dffffffecfff6aeda66ffe4acceefcc86e8055b400ffc052afffab17c
  | 1, 9 => 0x92ab6fffff80afffff567f800000551546deaaaa0acffe4aadbffffe02bbbbbd11d6742ab7d40afb2aaaafff3f3ff5497fe007f5ff550fffe7f5fedfffffedf5555f50a3edfbfffffff26bbbbbf37d65bf7feabaae487ffffefd70
  | 1, 10 => 0x25cdb4cd335b3ccccacdb4bfffffffffffffffffffffff7befb55d56203fffffdcb85bf2ebff5f36f7ffae6fffe6dfdb6edbb7ff88a8aa9d1ffea92ffc00febfeaa1fffcfa3f81ea7a9dbd57fc3f9ff9b82fc2b0ae485500784c00
  | 1, 11 => 0x6d549000007f500000a9807fea92ffc00febfeaa1fffcd23c00aa2a8dbd57d43d9fffffffffffffffd5557d4e8fb7effd5755c90fffffdfae1ffffffffffffffffffffffdb7d25bb2a9fff73d03f7f7dbf7fffffff6f7ffffefffe
  | 1, 12 => 0x5cf1c2f8be3efa0a0ca151e4b892cc910db9998819bca800000000000015554158b87ffffffffffffffffffffff25cdb44511490ccccacda404b9b6ccb32db9999959bca9a3f01aa6a9dbd53f03f1f7a678c1745d1f7e878478bcf
  | 1, 13 => 0xb7efff77ddedcfffffdfef40000000000000aaaa0ac5c163c50be2f8dbfc3c33c1e7f6aa4bd4003faaaaa87fff3fcffc7f9fe7eff5ffcff7fedaa92551549340000153a30833018862193113303319536feda2288a486e7e57ed60
  | 1, 14 => 0x481000000012155550762e2b9e385f17c7dfe1e19e2f3ffd525ff801fd7fd543fff9fffffeabaae487ffffffd704cf082e8aa3efd0f00f179e634aa5f17c835e1e18b1f33a3f81ea7a9dbd57fc3f9ffdbf7feabaae487ffffefd70
  | 1, 15 => 0xff5497fe007f5ff550fffe6b9e380a028101e1e19e250095125110012433110336902e78e17c5f1f7d050650a8f7dfdf6fdbf7fffcfcefdfdffffffaaeab921fffffff5c173c70be2f8fbfc3c33c5e7ae78e17c5f1f7fafae7bbff
  | 2, 0 => 0x25cc9665886dccccc0cde5490200551546de0000040a3e16aa5ea7a826957fc15ffe4955b6abaadb2fffffab173fffffffffffffaaaafa9d1f6e1ffaaeab9215415e130009736d99665b726666a6f2d507703d4f53272aff86f3fe
  | 2, 1 => 0x5cf1c2f8be3eff0f0cf179ffffffaaeab921fffffff5c1b7ffe007ffffc02abea607dbf7fffffff6f7ffffefffe14e1c2f8be2cef0f0cd179dfffffffffffff5555f53a3f7befbffffefbeaaabe85478b80fc2b0ac487faafabd70
  | 2, 2 => 0x10a142f8be00af0f0c5079897e0755d576feb5e07e1f3e4aadbffffe02bffffd59fe2e78417c551f7f878078bcfffffffff55ff5aaaafa9d07ffebaffd7cfffffeb9ffffffd525ff801fd7fd543fff9b6fedb76ddbffe676576faf
  | 2, 3 => 0xffffffffffffffafaff9f9ffffffaaeab921fffffff5c3b7fedfb7edfff77febffffffaa4bff003faffaa87fff31701f85615890ff55f57ae0b9e385f17c7df4b4b94eafe8c38f41d070417d7cd7ab86f7df7ffffdf7ffffffbbff
  | 2, 4 => 0xed5497ec007f5dd550fffe70d8716c5b15998787386c685c07e15856242a803c06007faa4bff003fad500054e83ffffffff55ff5ffffffffe76e892aac00921feaa1bf5c09736d99665b722222a27057faa4bff003faffaa87fff3
  | 2, 5 => 0x25cdb665996dcccccacde55ffffffffff9355555f53a31b7ffe007ffffc02abea607fffffffffffffffffffffff6d549000007f500000a9806b9e380a028101e1e19e2502dfbfffffffb7bebebf67e77faa4bff003faffaa87fff3
  | 2, 6 => 0x1bdf7dfffff7dffffffeeffdb7f6dbb6edfff73f2bf7f7fffffffffffffffffffffffff5497fe007f5ff550fffe76fdffaaeab921fffffbf5c1b5525bb001fd771503f7f1f47f03d4f53b7805505428f
  | 2, 7 => 0xb7cdb7ff996dcffddadfff491e00551546deabea1ecffc00000000000015554158b852f74bf6f536f6eff86fffefffffd5755c90aaaafa9800b9e385f17c7dfe1e19e2f3edfbfffffff26bfffff7ffe12e6db32ccb6e4444544e0a
  | 2, 8 => 0xb7effd5755c90fffffdfae00156d552ab6ca0155e00a0e48001ff800003fd54159f80854b37edf8057e7e72a3ecedffb7edfb7ffddffafffff6fdfffffffdbdddddf9beb9e955a15857d96a803ea001d1871e83a0e080505184400
  | 2, 9 => 0xa5efb7edfb49addffadfff829c380a028101e1e19a25005c07ebfafeffea803c0747ae78e17c5f1f7f878678bcf92ab6fffff80afffff567f84a892cc800da9988819bc8802ada007fe02802abc00067e7fe3fcff3f7faffe7fbff
  | 2, 10 => 0x25cdb665996dcccccacde546bdbedfb7e935f9f9dbbfb122649996644a7333299194f6ffdbf6fdbffeeffd7fffffff5d7febe7fffff5cfffff6fdfffffffdbdfffffbfff9b552400001fd555543feb9b6aa4800003faaaaa87fd73
  | 2, 11 => 0xda10019a001212200020103ffffffffffffffffffffffffffffddf77b72aaabea7054955b7ffffc057ffffab3fc00ab6801ff80a00aaf00019fffffffffffffffffffffffffffffffffffffffffffff92a248000036a0000044c02
  | 2, 12 => 0xa5efb7edfb6deddffadfffdb576dfffff257ffffeecff52040000000484000008000d1871e83a0e080707186420000002a8aa00a0000000519b420033400242eeaa0ec7c6dfbfffffffb7bfffff7fff2ff8fd7f5fdfffd787f8fcf
  | 2, 13 => 0xffffffffffffffffffffffe4a892cc800da9baaa1bfdcbfffffffd57fd7ffffffff992e64b10c436e2266066f2a90ab47f9fe00af5ffc567f9fffffaaeab921fffffff5c1f7f7dbf6fdfffb3b3bb7d792e6db3288b6a6666566f22
  | 2, 14 => 0xe8fe07a9ea76f55ff0fe7fefbfbedfb7effff9f9dfbfbc1306098260b330302305855bf7fffffff6f7ffffefffeb74497fe00490ff550dffe04b9b6ccb32db9999959bcab6aedbffffe02bffffdd9fe12a24b76553ffe622066faf
  | 2, 15 => 0xb7effd5755c90eeeefcda404b8b24c130db98181193c289736d996652633332b379412f7ff32fff6f66777e6f2e25effc4555c90cceefcda40b9e385f17c7dfebeb9eeffc9736dbb665ff73332b37d5ffffffffaaffafffffffff3
  | 3, 0 => 0x1701f85615890aa00f018016fdfffffffdbdddddf9bebadfbfffffffb7bfffff7fff7ffffffffffffffffffffffda32019a6212333330321aadaa9200000fea000015300f28482409024840c0c48808ae78e17c5f1f7f878678bcf
  | 3, 1 => 0xebfe3fafebf7f5fff3feffe4b9b6ddb76fff999959bebfffd75ffaf9fffffd73ffff92a248000036a0000044c02c8f007a8aa36f55f50f67ffffffffffffffffffffffffc9736d99665b732322b278512e6da2288a486666566d20
  | 3, 2 => 0x1701f85615890aa00f018014bdf6fdbf6dbd99dd59beba97bedfb7edb7a22aaa274700000000000000000000000da324bbaeeb6f33335325bf2556dfffff6dfffffeacfffa3fdbea7ffdbd57ffff9ff80550000f5005005500000c
  | 3, 3 => 0xe8fe07a9ea76f55ff0fe7fe91e00551546dea1e01e0f3c9512599001b533110337917fffffffffffffffffffffffffffd5755c90fffffffae0fbeba5f17cfffe1e19f3f3d3142000000f9400002840192e6db32ccb6e6666566f2a
  | 3, 4 => 0x5ff1fafebfbffaaa0fa1d1f4f9f7ecfb3db99f9f79fcebffffffffffffeaaabea7478b80482b000485500000c00a54497ec006d4dd550dffe4280380a0281014001802001fd57e15857fd6a803ea60180449332cc8046666522328
  | 3, 5 => 0x92ab6fffff80afffff567f9fffffffffffffffffffffffa15014000100155543f8b87faa4bff553ffffaa87ffff48f002a8aa36f50f00f079eb9e385f17c7dfc1c19c2e3c00000000000015554158b812f7ff32fff6f66777e6f2e
  | 3, 6 => 0xfaff6ffffff6fffffffe7ffb4649775dd6de4444a40a3ffd525ff801fd7fd543fff9fffffeabaae487ffffffd70fffffffffffffffffffffffffffffffffffff5f5ff3f3f6aedbffffe4afffffdd9fe92f7ff32fff6f44557c4e0e
  | 3, 7 => 0xffffffffffffffffffffffff5fedfffffedfffffffcfffb7fa5ea7a9ffd57fc3ffffb42a0000003b28000054003ff549556007f5ff550ffae66bdbedfb7edbdf9f9dbbfba803814050100000280200012f7fe22ffe4d66777e6d2c
  | 3, 8 => 0x120048120480022005000012556deefbb011ffffeacde09736d99665b737776b7fbd1be6ff3bcef6e77667e6f2afffffd5755db1fffffffae24a8b6cc822da9988959bc8ba3f81ea7a9dbd57fc3f9ffa4780154551b7a8780783cf
  | 3, 9 => 0x7dfdf6fdbf7ffa8a8ea9d1e4b9b6ddb76fffbbbb5bffffa3f81ea7a9dbd57fc3f9fffffffeabaae487ffffffd70b7edf7ffbf6defffdedfffc6bcbadf97cdbdf9e99bbfbbebfdb55d57003ffffff8b812e6db32ccb6e6eeed6ff7a
  | 3, 10 => 0xe8fe07a9ea76f55ff0fe7fe4a892cc800da9988819bc897fc7ebfafeffeaa83e8747dbe6dbff88a487feed6fff0da32499a66923222252010abfe3f5fd7f7fff5e1fe3f3f6bc92eebbadbdcfcd7c9efffffffbbeef6e7fffffff7a
  | 3, 11 => 0x25cdb44511490ddddadfae16fdfffffffdbdfffffbfff85c07e15856242a803c06006d5db489aac0019ddf99050000000000000044440442412556dfffff015ffffeacff3ffffffffffffffffffffffd1071683a0e000787987030
  | 3, 12 => 0xb7efffff55ed4fffffdffe5b4200ffc00243feaa0ecfc45c2fe15d56242a82bc06006d0800cd0009099888190d1b7efffffffffffffffdffff0404120481000060620404368c926699a48ccccd4c86afeaa4bfe003fafeaa87fff3
  | 3, 13 => 0xb7efffffffedefffffdfffc00000551546de0000000a3c97bff997ffb7b33bbf37972e78e17c5f1f7fafae7bbff00000000000000000000001fffffffffffff5555f53a3e8c38f41d070403c3cc3a187feedbffccbfeffeed7fffb
  | 3, 14 => 0xff55fffe15ff5ff55ffffe76bdfeffbfedbdfbffdbfffbebfdbfffffdbfffffff9ffb6fedb76ddbffec7c57cfcfda32499a6692333335321aa4bdffccbbbdb999ddf9bcab68c9266912484cccd4c868d2e6dbf6ccb6e6eeed6fffa
  | 3, 15 => 0x1601e85615880aa00f010016fdfffffffdbdfffffbfff9204000000048444440c82881801c0300c0805001804005cf1c2f8be3eff0f0cf179eb9e385f17c7dfebeb9eeffc9736d99665b722222a27057fffffffffffff7777f6faf
  | 4, 0 => 0xab6801ff80a00aaf0001800000551546de0000000a3ffd57fff857fd7fd57ffff9ffffffffffffffffffffffffffffd5755c90fffffffae191f40f53d46deabfe1ecffff3ff1fe7f9fbfd7ff3fdff8955b409ffc05115578000c
  | 4, 1 => 0x5cf1c2f8be3eff5f5cf77fe4b9b6ccb32db9999959bcabfffa5fffa9ffeaaa82a747c955b7ffffc057ffffab3fcfffffd5755ff5fffffffae76fdfffffffdbdfffffbfffb6840044800000cc440c8286d0801dd001b299888192d3
  | 4, 2 => 0x92ab6fffff80afffff567f92556dfffff015ffffeacff097bff997ffb7b77fff7fbf6d1924892240011112900005df1d2f8be3fff0f0cf1f9f2556dfffff6dfffffeacffc9736d114452437776b7eb8747a03d4553b7aafa87f3ff
  | 4, 3 => 0x25cdb665996dcddddadfef524049224890004606a040409736d114452433332b36906e7de3fcff1f7faffe7bbff6d5490000049000000a9801d1fc5f53d7edeabfe7fcffc000000000000044440482812f7ff32fff6f44557c4e0e
  | 4, 4 => 0xda3249124480033335320a12556dfffff015ffffeacff3a3f81ea7a902957fc3f9fe7ffffeabaae487ffffffd70ff5497fe007f5ff550fffe6420820000082000000110036bedbffffedbffffffd9fffffffeabaae487ffffffd70
  | 4, 5 => 0xa30e3d0741c100f0f30e8604b9b6ccb32db9b9b95bbdabfd525ff801fd7fd543fff9ffff4bfff53ffffff87ffff354496fc006d4fc540ddfc591f40f53d46deabfe1ecffd20c920019a48c008948002ffffffffffe4d7ffffffffc
  | 4, 6 => 0x25cdb665996dcddddadfef4bde3d5fd7f7dff5e1fe2f3e00001ea0000015554159f812e6db32ccb6e6666566f2a92ab6fffff80afffff567f84b9b688a22921999959b48173efabe7fefbfc3ebfc5e78055b554ffdb7805578028f
  | 4, 7 => 0xfffffffffffffaaaafa9d1f6fdfffffffdbdfffffbfff97bc72beafafbfcbc37c5e7dbf7fffffff6f7f7f7eefeefffffffffffffffffffffffdbff6fdbf6fffbbff5ffffc000000000000014140181812e6db32ccb6e6464564f0a
  | 4, 8 => 0xe8fc07a9aa76f55fd0fe7ff6fdfffffffdbdfffffbfffbfffff55d57243ffffffeb8742a03d4553b7aaaa87f3ffb7efffffffedefffffdfffdfffd2fffd4ffffffe1fffffebfdbfffffdbfffffff9ff92a24b320036a6eaa86ff72
  | 4, 9 => 0x5c5082f8aa3eff0500f179fd1fc0f53d4edeabfe1fcffe4aadbffffe02bffffd59fe12e6da2288b6a6666566d22e8fe07a9ea76f55ff0fe7ff2556dfffff0155555e00a3368c926699a48cc8c94c062b6aa4800003faaaaa87fd73
  | 4, 10 => 0x5cf1c2f8be3efa0a0ca151e4b9b6ccb32db9111151382bf3ff154551203d7ff3fcb84955b7ffffc057ffffab3fc5cf1c2f8be3eff0f0cf179e4bdbeccb7edbd99d9d9bcbbfd525ff801fd7fd543fff9b6aa4800003fa8000054c03
  | 4, 11 => 0x6d549000007f500000a98064b9b6ccb32db9999959bca973c70be2f8fbfc3c33c5e7ef2843ff001f2ffaa87bbf3faff6ffffff6fffffffe7ffffe92ffd54fffffea1ffffc9736dbb6edfff3332b37d780000000000000000000000
  | 4, 12 => 0xfffffd5755c90fffffffae0daa9200000fea000015300c5c07e15856242a803c06000b80fc2b0ac485500780c00edfe97edea7ffddff0ffffe01564003f601401554000337befbffffefbeaaabe854792a24b320036a6622066f22
  | 4, 13 => 0x1701f85615890aa00f01801fffffaaeab921fffffff5c0140240000024000000060012a248000036a0000044c02b7efff77ddedcfffffdfef44b8b2cc930db9998919bcaba3f81ea7a9dbd57fc3f9ff92e6db32ccb6e6666566f2a
  | 4, 14 => 0x6d549000007f500000a980642082000008200000011003fffff55d57243ebebfe6a051871e83a0e080787987430254490000049000000898014f9f7a8ea39219f9f79f4c368c926699a008cccd4c86a0055b400ffc05005578000c
  | 4, 15 => 0xff5497fe007f5ff550fffe7d1fedf53ffedeabffffcfffa3f81ea501d9557fc3f9f9fffffffffffffffffffffffb7efffffffedefffffdfffd2556dfffff015ffffeacff12040000000484000008000d1871e83a0e080787987430
  | 5, 0 => 0x92ab6fffff80afffff567f80000000000000aaaa0ac5c24aadbffffe02bffffd59fe41010481204000181881010b7449776006d4ff550dfee5fffffffffffff5555f53a3ffffff55d57243ffffffeb8747f03d4f53b7aaff87f3ff
  | 5, 1 => 0x501b044110908800a01800b9f7d5f3ff7dfe1f5fe2f3c02850002f80280283000065bf7fffffff6f7ffffefffe00ab6801ff80a00aaf000184b9b688b32931999959b4a097bffbb7fffff33bbf37d7ed1924cd33491bbbbabb1f5
  | 5, 2 => 0xe8fe07a9ea76f55ff0fe7fe2e03f0ac2b1215401e03003ffffffffff26bffffffffe2ef8f97e5f9fffc78778fcfe8fe07a9ea76f55ff0fe7fe6bdbedfb7edbd5151d13a3bffffffffffffeaaabea7479be6ff3bcef6e77667e6f2a
  | 5, 3 => 0x92ab6fffff80afffff567f92556dfffff015ffffeacff3fd525ff801fd7fd543fff9ee7de3fcff1f7faffe7bbff25cdfe659dedcccccfcde55d1fc0f53d4edeabfe1fcffd7fc74bfaf8fffebc33c7e7dbe6dbffccb6e7766566faa
  | 5, 4 => 0xffffffffffc9afffffffff9d1fc0f53d4edeabfe1fcffe4aadbffffe02bffffd59fe0000015455127000000028e92ab6d57ff80afffff562f9b576dfffff257ffffeecff5f7f7d15455243f3f3bf6b05bf7dbfffdb6f7fffd6fffe
  | 5, 5 => 0x5cf1c2f8be3efe0e0ce171f2556dfffff015ffffeacff3b776dfb665ff77776bfffda408000000090800001000192ab6fffff80afffff567f9ffffffffffffffffffffffc000000000000000000000024780154551b7a8780783cf
  | 5, 6 => 0xb7efffffffedefffffdfffddbff6fdbf6fffbbff5ffffcd7b7d15455243f3f3b76b000000000000002aaa82b170fffffffffffffaaaafa9d1edaa9200000fea000015300ffffa5fffa9ffffffc3fffffffffffffffffd5557d4e8f
  | 5, 7 => 0x1701d05614090aa00c0180000000551546de0000000a3c5c07e15856242a803c06000000011044126000000020afffffffffffffaaaafa9d1e9020000000242000004000573c70be2f8fbfd3d33d5f78b80fc2b0ac485500780c00
  | 5, 8 => 0xab6801ff80a00aaf00019421c6a0a828201a1e41d0c002ada007fe02802abc00066d5db7ffffc95d55579028d000002a8aa36f000000051e4b9b6ddb76dbd999959beb80028a005060000028c00007faa4bff003faffaa87fff3
  | 5, 9 => 0xdabb699bff92b22aaf2011b6fdfffffbbdb9fffffbffeadfbffddd57b53fffff7fb912f7db32fdb6f6677566f2e5cf1c2f8be3eff0f0cf179f2f57ffffff135ffffeafff04805a15856002a803c00007ffffeabaae487ffffffd70
  | 5, 10 => 0x2a8aa36f000000051fb46083344c246666286435768c926699a48ccccd4c86a92e6db76ddbffe666566faf00000000000000000000001fffffffffffff5555f53a3c00000aa2a8dbc000000147b6aa4800003fa8000054c03
  | 5, 11 => 0xfffffffffffffaaaafa9d1eb9e385f17c7dfe1e19e2f3db776d99665ff73332bb795fffffffffffffd5557d4e8f00ab6801ff80a00aaf000196fdfffffffdbdfffffbfff8000002208848c000000042ae78e17c5f1f7f8f8e79bdf
  | 5, 12 => 0xff5497fe007f5ff550fffe60000000000000aaaa0ac5c2dd125ff801b52a800227417faa4bff003faffaa87fff35cf1c2f8be3efa0a0ca151ffffffaaeab921fffffff5c133c60ba2e8fbf43c23c5e7ffaa4bff003faffaa87fff3
  | 5, 13 => 0xfffffd5755c90fffffffae04b9b6ddb76fff1111513a3d22eda007fe4ac02abc8006f47a03d4553b7aafa87f3ff5cf1c2f8be3efa0a0ca151f6fdfffffffdbdfffffbfffbfffff55d57243ffffffeb800000000000002aaa82b170
  | 5, 14 => 0xa5efb765d96dcddffadfef5fffffffeabfebffffffffcd23c50aa2f8dbd43c33c1e78000b4000ac000000780000ff5497fe007f5ff550fffe7d1e80f5154edeabea1fcffc95125bb001fd73110337d1fffffeabaae487ffffffd70
  | 5, 15 => 0x25cdb665997fdccccacde576fdffeefbbdb9ddddf9bca800000aa2a8dbc000000147ef78e3ff5f1f7fffae7bbff4810008822123000002010a4b9b6ddb76fff1111513a3c9736dbb6edfff3332b37d792e6db32ccb6e66e6d67f3a
  | 6, 0 => 0xda32499a6692333335321aa4b9b6ccb32db9999959bcabfffff55d57243ffffffeb80b80fc2b0ac485500780c005a104812049212200520002b9e385f17c7dfe1e19e2f3c00000aa2a8dbc000000147fffffeabaae487ffffffd70
  | 6, 1 => 0x1f4a80ffc00ecbfeaa1fcfcffffff55d57243ffffffeb8747f03d4f53b7aaff87f3ff92ab6fffff80afffff567f9fffffffffffff5555f53a3fa3f81ea7a9dbd57fc3f9ffffaa4bff003faffaa87fff3
  | 6, 2 => 0xda32499a6692333335321ab6f9b6eef32db9ffbb5bfde802ada007fe02802abc00064955b7ffffc057ffffab3fcfffffffffffffaaaafa9d1e99e10551547dea1e01e2f3e97bed5154524377feb7eb812e7df32ecf6e66675e6f2a
  | 6, 3 => 0xb70ffd5755c90aa0af098000000000000000aaaa0ac5c3fd525ff801fd7fd543fff9ffaa4bff003faffaa87fff3b7cdb55711490ffddadfae090200000002420000040007ffffffffffffeaaabea74792e6db32ccb6e6666566f2a
  | 6, 4 => 0xfffe97ffea7ffffff0fffffd1fc0f53d4edeabfe1fcfffffffffffffffeaaabea747dbf7fffffff6f7ffffefffe25449664006d4cc440cde45fffffffeabfebffffffffce8c38f41d070403c3cc3a187fffffffaaffafffffffff3
  | 6, 5 => 0xe8fe0721c864c55ff0fe6f46e0bf0ac2b9215401e1300000000000000000000000007faa4bff003faffaa87fff30000000000000505005028000000551546de0000000a3fffffffffff26bffffffffe12e6db32ccb6e6666566f2a
  | 6, 6 => 0xffffffffffedefffffffffdfea92ffc00febfeaa1fffcffffffffd57fd7ffffffff9dba24bff0036a7722066fa200000000aa00a0000000019fffd2fffd4ffffffe1ffffd33c60ba2e8fbf43c23c5e7f47f03d4f53b7aaff87f3ff
  | 6, 7 => 0x6d549000007f500000a9807d1fc0f53d4edeabfe1fcffe8038140501001557c178b87e7ae3fc5f3f7fafae7fbffff5497fe007f5ff550fffe7fea92ffc00febfeaa1fffcc000000000000000000000012e6db32ccb6e6666566f2a
  | 6, 8 => 0xfffffffffffffaaaafa9d1e4b9b688a22921999959b481f7f7dbf6fdffea2a3aa747c955b7ffffc057ffffab3fc25449664006d4cc440cde44daa9200000fea000015300c02ada007fe02802abc000612e6db32ccb6e4444544e0a
  | 6, 9 => 0xb7cdb7ff996dcaa88a89d15d1fc0f53d4edeabfe1fcffffd525ff801fd7fd543fff992e6db32ccb6e4444544e0afffffd57ffc9afffffffaf80156d002ab0000155e000028c38541d010403c3c03a1812a24b324436e6622066f2a
  | 6, 10 => 0x5cf1eaf8bfbeff0f0ff179ebfe3f5fd7f7ffffebfefffc9736d99665b722222a27057ffffeabaae487ffffffd7000224800668020022500009ffffffffff935fffffffff24aadbffffe02bffffd59fe6d5db6abaac007ffffbb170
  | 6, 11 => 0xff5497fe007f5ff550fffe600000551546de0000000a3e02a814050000157fc158b82e78e17c5f1f7d050650a8f000000000000055550562e1bdf7dfffff7dff5f5fe2f3ffd525ff801fd7fd543fff9ffffffffaaffafffffffff3
  | 6, 12 => 0x1701f85615890aa00f01801461c7a0e838201e1e61d0c3fd525ffaa9ffffd543ffff80000154001b28000000283e8fe07a9ea76f55ff0fe7fe6bdbedfb7edbdf1f1db3f3923c00aa2a8dbd43c03c1e780449000cc8040044500008
  | 6, 13 => 0xe8fe07a9ea76f55ff0fe7ffb4649334cd2466666a64357a3f81ea7a9dbd57fc3f9ffdbf7fffffff6f7ffffefffe48100000000000000020001b4649334cd2466666a643549736d996edb7b3332b379712e6da2288a486666566d20
  | 6, 14 => 0x928927ff99008ffdda567f1d3fc2f53d4efeabfe1fdffc02ada007fe02802abc00066d192489224003bbbabb170fffffffffffffaaaafa9d1edaa9200000fea000015300ffffff55d57243ffffffeb800000000001b28000000003
  | 6, 15 => 0x92ab6fffff80afafaf50798fbfbeceb3adb9f9f9dfbdab7befbffffefbffffffddffbefefb7edfbfff676776faffffffffffffffeeeefedf5efbebadf97cffff9e99fbfbfb7fedd9765b7377febffbd7faa6fff027faffaaaffff3
  | 7, 0 => 0xfff5d7febe7ffaaa0ca9d1fffbb6ffe22febffbb5fffcffffffffffffffffffffffffe7fe3fcff3f7faffe7fbfffffffffffffffffffffffffffffffffffffff5f5ff3f3d73e79bf6fcfbff3f3bd5f7ffffebffff3ffffffe7ffff
  | 7, 1 => 0xffffffffffffffefeffdfdfbdf7dfffff7dff5f5fe2f3ffffffffffffffebebfe7e7ffffffffaae487ffffffff0a30e3d0741c100f0f30e861d9ff0fd3f4fdfabff1fefffffd75ff851fd7ffd73fff9ffeedbffccbfed544554e8b
  | 7, 2 => 0x92ab6fff55800fffff567e1fffbefff7effffffbdfffffa3f81ea7a9dbd43e83e1e7ffaa4bff003faf722076fa3f8ff47f9fe76ff5ffcfe7feb06081304c24660608603177bc71ffaf8fbfffd73ddffc90003ff000005500000280
  | 7, 3 => 0xfafe07ffea76fffff0fe7fffffffffffffffffffffffffa3f81ea7a9dbd13b83b1d7f42a03d4003b28000054283ffffffffffffffffffffffffffffeeeabda9fffffffdcbffffffffffffffffffffffc1051683a0c000787983030
  | 7, 4 => 0xfaff6fffffc0affffffe7f9ffab2ffd30ffbffab1fffedf5525bf001fd7f1503f7f1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdff7fdffff7ffbfffffffaebff5f3fffffae7ffff
  | 7, 5 => 0xff549776006d4ff550ffee5ffffffffffffff5f5ff3f3ffffa555d01243fffc3feb876ffdaa2a8a486effd7fd70ffddb777996dcffddaffef5fdffdffffffdfffffffeffffffffddf77b73fffffffbd7faa4bff003fafd2807cfc3
  | 7, 6 => 0xfffffffffffffffffffffffd1fe4fdbf6edfbbff5fcffffffffddf77b73fffffffbd7ffaeaab0a2487ffae7fd70fcfe87f9ea7eff5ff0ff7ffffffffffbbffbffffffffeffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 7 => 0xfffffffffffffffffffffffffbb6fff32ffbffbb5fffefffd75ffaf9fffebc33e7e7f6ffdbf6fdbffc455554e8f210c3405014100c0c20c840fbbb6dfb32ffbf9b95fbfae4aa81fffa802bfffc159fe7ffffffffffffffffffffff
  | 7, 8 => 0xedffb7edfb7ffcceeaedf5fffffffffffffff5f5ff3f3e8c105418010403c1403a187fffffffffffffffffffffffff5d7febe7fffff5cffffff9ff8ff3fcfdfe1f59f2f3fffffffffffffffffffffffe41900c43109188998190d5
  | 7, 9 => 0xfffe97ff407f5ffff0fffe724449334cd0046666a243525bafbffffeb3bfffff5dff7fffffffffffff5757f4f8fdefbefffff88affffff77f92556daaeab0015555e00002cbbdbfffff93bfffff79ff7fffffffffffff7777f6faf
  | 7, 10 => 0xffddb7ff997fdeeccaedf57fffffeefbbdb9ddddfdbcabfffffffffffffffffffffffffffffffffffffffffffff7cfdc6f9be7eff4fccfd7dfbdf7dfffff7dffffffeefffa3f814050100002a82a0007ffffffffffffffffffffff
  | 7, 11 => 0xff5497fe00490ff550fffe1fffffffffffffddddfdbebffd52555801242a8002a6007ffffeabaae4877777f6d20ffddb7ff997fdffddaffff7ffffffffffffffffffffffff3ff1fe7f9fbe82ab2a547fe7fe3fcff3f7faffe7fbff
  | 7, 12 => 0xfffffffffffffffffffffffffbb6aae22921ffbb5ff5c202a81ea7a802802a8001464950a3ff5f0057ffae2b3fcffdc97ff887fdffdd0ffff7ffff6ffff6fffffff5ffffffffffddf77b73fffffffbd3efefb7edfbfffc7c77cfcf
  | 7, 13 => 0xffffffffffffffffffffffffffffeefbb931fffffffde3fffffffffffffbbbbfb7d7fffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1004 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1004 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1004 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1004 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 1
  | 7 => 396
  | 8 => 194
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x3f95bfc4
  | 7, 0 => 0x25b09a1424e08d72249f76b323d66c0123bd7fd623981680237cdf7522e324e6228d49a2220049b521aab8b821811b9d20e5525020cdd001202c095d1f88a60e1dd37b561d5ce7251c9b824018780cfb1838238b17c643f816d9da461677a1761634d81615323cde14ea121414cb53df14435b7513f7d32513a9910b130cb9c81268610c12344f221221086011ed677b10c14a931002ae950fd0eae90f3ad1d20c7697f70b20270b0ae507220ac65b250a8dbed60a27a3d7099b0d3f091783d60894833f07c4f17b079798d60644aa03060a6a3f05adbcb60508f76c04f27c6e04ddda7904bc78390469870f039d8bc8035deb4a0285c8da00ddacaa002bd691
  | 7, 1 => 0x4ddd2f934c76b6584bf172314a4638e3487a7262449cab7f447f081143c02be14238d4a842281bed421dfd1941f4c3ec41c9edef411cef863f341a963e87bd2c3e29e5f33e2400eb3e06d4c33d7fd1de3d79f0be3c5a87423c1d7d8b3b54e5a03ac8ab9f39b588833926d0fb37230fee36fff84636e9b4de343e2e1c3431acea341521d8330fd5ca32f7a626327e91ab32607e9c3202a67730fdb59830cc821c30166e862ff1a14d2fab20bf2f3b37e52eecde952e8bd2fe2e51cea52dc2dfc42db8c1c32d3c4e342d2626e52c6796e52bb7946e2ba14e5f2a0e87c72a05234829d8b8d129a144a8287f38ec28370b7227b71d742795f4ba27531fb926cf67d3
  | 7, 2 => 0x7b3c6fc47b2df68d7a7d51517a4dbe1a79f6d084787d4dbb78273e627676ddd1744b2fc6740f871772ba791d728c1df77261ed79722f1a6071b922287157496570c409cc6e872d706da735336d9e99316d9071996d0f56f16a77f3216a7398016889e07367fe6ecb6770f19466dbb401668d86cd65cee4de64b2fce3640b0b2163e67dd563e0daa3638ebfe462ccf2c461f528b4617e618d60fd27c85fc444005f58cc9f5e7a48b85e542e935dce8e755d2738d75d2251fb5c75eba05c35b7855c19f3645aa9b19959b50b9859775ad458ff5b21588dd5fc57b394f053f4d42851b27c0b51383797508cb8124ff74e764fee32ef4f794c924f29e0d14f10b6a2
  | 7, 3 => 0xa5d11986a4e9eed6a49e2640a46037bda22fb625a11191f4a0ef8ea5a0d8e4b1a0b572eaa0517a1aa00a0aa49f1ecaed9ee8402f9ec525f09db7aeba9d693aad9d2c109c9a3a2cdd9937aee398b85969973c9ebe973c8cc797033c9d96d95f6595c5ea9c956f33f7951d19389085ce4d9066cae39008a20c8faa386b8f9cdb348eebe2598eac1c1c8da84cb88da82eed8d6196138c9120fe8c5bedf68c3546d98b41cc588afb01f28a6c67b38a6a919c89e1cbbf89a8159287fa661785d32e13846045eb84408b8683b5fb2482bdd06b8146080f8031dae5800163fe7f16c98d7f0181c57ef40c837e1a41d17dab24af7d6d98b07bad60697b694c667b605707
  | 7, 4 => 0xceb9b6ddcdb5eb8acd6fec94cd221a8cccf611f9cc76e58bcbc0b069ca0578e5c9c41893c8894cafc8024131c7e3b267c4a68e92c439c78cc412c2bac3f6374ac219a844c1816788c11c134cc03691f8bf9eb5febeeed9bebe31eb63be28080dbe1ecd1cbd3559e1bd343ab3bd0f724abc6a13d8bbacd4a2ba28122bba1b9cc9b99d2edcb98de3f4b7a087e6b7599c14b73af671b5c72fceb3a760c3b398956eb2ab3aa7b28eac9cb288bb04b1bad7c1b14d27d4b1209a82b01f7f16affadb47af18598aae532b4aae42d19aadb31973ad46f683ac013418ab658904aa66fef0aa2adcf2a9873909a8a488f4a890d603a84c7657a80442f3a7d3d57ba7732e94
  | 7, 5 => 0xf65cc7a3f5fe56ccf5c820e0f5aa601df473714bf0efa983f0c1a738efea4737efc8a02fee232b98ec95637bec3446d8ebf8ab0bebc13645eb693e5beb5b6847eb1bcae4eab87239ea43a18aea27aeb4e888e5d8e804970ae772088ce6d02b6de5fdd998e59e1bbbe3d1af63e30f56ece2aef3d6e2989782e270f368e2409462e1693461e11b01c6e0943642dfcc4edcdf9f142bdf752a01df5e8ecfdebad3e1dcf3e258dc944d12dc48edbadc3ecb7bdc1e7956db89aee9db640746db57d808db4e918ddb126aabdaeafa2fd9c403e7d8bcdf0bd7eff94dd7b78622d70629ebd7004d53d53a5323d4f9c91cd40fa247d3a96ad8d29feb48d1f036bacffe75a4
  | 7, 6 => 0xfffc5d93ffa51c9eff17005dfef5b678fe2600bafd5d2f32fcef2995fb762a92fb48ea22fa63eaaef8ad77d9f72cb833
  | 8, 0 => 0x53064a7250a5f51e4f8c4ec84b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740e84f8e40c7e7073f2081f13ef803273d4653de3cecc752378e462f375cae67373921053674907335758c3a353ad8eb343d60ba31cd2cc23152d1b92eada9342dbc729b298a64c928775138281f543524ebbc0223ba19b02337f35b1aea0a4d1795e897166637bb15d593211583786213753dcd134c04e311f56dd81148f4dd113370610fccaf800f3fa5900f1efb710ebc67fb0e0eabe20dd52f760c0d30c80a318f15089092cb0833f081074f616d060e4837053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xad236b49ab2c30bbaa179779a390573ea31aba409f1e214a9ea809f79db428559d88b8ae9c2db8489b53d3019a2e810c96d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548e2c693f8dbb17a38cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b858162dfe37df89e587d7af2fe7b9511f57b42f73677e7dc9d769239d8762e800a7583527674c2d76b74b531aa748f851c73f5bfea73ce2ab6701cc08b6ffad12e6fdeeb236dbc6b376be756ea687be4eb6673a3f364fe0ced62c0d36d61ea5a3f610435b360e2837260b4fdac5d931383586cdc5d57071c3856be7b5a55eec6f455ca6f1f
  | 8, 2 => 0xfb7dff07fad91c3efa8ae9a3f9cf5244f98822def6288c93f60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf08bbb4af023cf4bed407379eb937f53ea6b2033ea52f08fe682d354e2a438f4e04b7191def13f23dd4e61d9d9ce1a0cd98aad38d8a178c2d85ec19bd3803890d33ae6d7d2cc32a8d20732cdd12c9509d037d80ccfa4eee7cf539ec1cd087d4bcbf8a2e1cad798a1c8d4d1d4c7b2b977c6961c3bc57106b6c319c056c28895cfc2838668c23db30dc11ea7c2c0847af0bf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6b2f317fab29d1a79b1c03c6daec60e88ad8c860fad2b887f
  | 8, 3 => 0xff4ee851fbb07c3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x18b0269c
  | 7, 1 => 0xd301266e
  | 7, 2 => 0x8b9145a8
  | 7, 3 => 0x29056281
  | 7, 4 => 0x801652a7
  | 7, 5 => 0x3bdb5331
  | 7, 6 => 0x831a7593
  | 7, 7 => 0x79609509
  | 7, 8 => 0x5e2248e
  | 7, 9 => 0x6588a4c9
  | 7, 10 => 0xc2601642
  | 7, 11 => 0x93e2c2d1
  | 7, 12 => 0xac7
  | 8, 0 => 0x683e9f2c
  | 8, 1 => 0x372ae8a2
  | 8, 2 => 0x4cd0430d
  | 8, 3 => 0x36d32c43
  | 8, 4 => 0x5645e750
  | 8, 5 => 0x7a28c88d
  | 8, 6 => 0x3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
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
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 90 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 90 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_688 : ∀ i, 688 ≤ i → i < 701 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 701 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))))))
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
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2657 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 2656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2657 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))))) (range_split (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 (range_split z7_1456 z7_1472)))) (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split z7_1616 (range_split z7_1632 z7_1648))))) (range_split (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728))) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 (range_split z7_1872 z7_1888))) (range_split (range_split z7_1904 (range_split z7_1920 z7_1936)) (range_split z7_1952 (range_split z7_1968 z7_1984)))))) (range_split (range_split (range_split (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 (range_split z7_2256 z7_2272)) (range_split z7_2288 (range_split z7_2304 z7_2320))))) (range_split (range_split (range_split (range_split z7_2336 z7_2352) (range_split z7_2368 (range_split z7_2384 z7_2400))) (range_split (range_split z7_2416 z7_2432) (range_split z7_2448 (range_split z7_2464 z7_2480)))) (range_split (range_split (range_split z7_2496 z7_2512) (range_split z7_2528 (range_split z7_2544 z7_2560))) (range_split (range_split z7_2576 (range_split z7_2592 z7_2608)) (range_split z7_2624 (range_split z7_2640 z7_2656))))))))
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
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1369 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1360 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1369 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672)))))) (range_split (range_split (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752))) (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832)))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))) (range_split (range_split z8_928 (range_split z8_944 z8_960)) (range_split z8_976 (range_split z8_992 z8_1008))))) (range_split (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 (range_split z8_1120 z8_1136)) (range_split z8_1152 (range_split z8_1168 z8_1184)))) (range_split (range_split (range_split z8_1200 z8_1216) (range_split z8_1232 (range_split z8_1248 z8_1264))) (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281920767581325481348076129925201920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102207__k11_aux

theorem PEqualNP.Outside.V_meta_102207__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325481348076129925201920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325481348076129925201920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102207__k11_aux.upper, PEqualNP.Outside.V_meta_102207__k11_aux.lower⟩
