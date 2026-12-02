import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129549__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xd8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5f505f505f505f505f505f505f505f505f505f505f505f505f505f505f505f50
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf00fff00f00fff00f00fff00f00fff00f00fff00f00fff00f00fff00f00fff0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xdfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8dfd8
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8888d8d88888d8d88888d8d88888d8d88888d8d88888d8d88888d8d88888d8d8
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xbb88ff88bb88ff88bb88ff88bb88ff88bb88ff88bb88ff88bb88ff88bb88ff88
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf005f500f005f500f005f500f005f500f005f500f005f500f005f500f005f50
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x300fff00300fff00300fff00300fff00300fff00300fff00300fff00300fff0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa88aa88ff88ff88aa88aa88ff88ff88aa88aa88ff88ff88aa88aa88ff88ff88
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa000a005f505f500a000a005f505f500a000a005f505f500a000a005f505f50
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x330000003300ff00330000003300ff00330000003300ff00330000003300ff00
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x88888888d8d8d8d888888888d8d8d8d888888888d8d8d8d888888888d8d8d8d8
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0000000f00fff00f0000000f00fff00f0000000f00fff00f0000000f00fff0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x8b88dfd88b88dfd88b88dfd88b88dfd88b88dfd88b88dfd88b88dfd88b88dfd8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x8a888a88dfd8dfd88a888a88dfd8dfd88a888a88dfd8dfd88a888a88dfd8dfd8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x888888888888d8d8888888888888d8d8888888888888d8d8888888888888d8d8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbb88aa88bb88ff88bb88aa88bb88ff88bb88aa88bb88ff88bb88aa88bb88ff88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf000a000f005f500f000a000f005f500f000a000f005f500f000a000f005f50
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x30000000300fff0030000000300fff0030000000300fff0030000000300fff0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x8b888a888b88dfd88b888a888b88dfd88b888a888b88dfd88b888a888b88dfd8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (2, 3), (2, 6), (5, 4), (5, 7)]
def r1sG : List Nat := [0, 1, 2, 2, 5, 5]
def r2sG : List Nat := [4, 3, 3, 6, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519117124612]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 9), (5, 4), (13, 9), (13, 12)]
def r1sG : List Nat := [0, 0, 1, 5, 13, 13]
def r2sG : List Nat := [4, 8, 9, 4, 9, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349704102916]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36a54
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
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

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 9), (2, 3), (2, 6), (2, 10), (5, 4), (5, 7), (13, 9), (13, 12), (13, 15)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 5, 5, 13, 13, 13]
def r2sG : List Nat := [4, 8, 3, 9, 3, 6, 10, 4, 7, 9, 12, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349704102916]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb2daeb8d5ebc12640dedb7b
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0fff005555fff0f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa464a8c46884
  | 5, 0, 0 => 0xa884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00073f80f80070f8c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25ee4a4e3febda1974b1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772927dd4de57e3d3b016bd3049
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 4, 20)] (by decide +kernel) (by decide +kernel) low_7

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (2, 3), (2, 10), (26, 10), (16, 24), (17, 19), (17, 25), (18, 19), (26, 24), (26, 27)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 26, 16, 17, 17, 18, 26, 26]
def r2sG : List Nat := [8, 3, 9, 3, 10, 10, 24, 19, 25, 19, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699408205832]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0c20e38186
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0d75abab8e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_28

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 24, 26)] (by decide +kernel) (by decide +kernel) low_28

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (2, 3), (2, 10), (40, 8), (42, 10), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 40, 42, 33, 33, 34, 40, 42]
def r2sG : List Nat := [8, 3, 9, 3, 10, 8, 10, 35, 41, 35, 41, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36464306096169]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0c60a58186
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80d75adaf8e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 9), (5, 4), (36, 4), (40, 8), (13, 9), (13, 12), (44, 12), (33, 41), (40, 41), (45, 41)]
def r1sG : List Nat := [0, 0, 1, 5, 36, 40, 13, 13, 44, 33, 40, 45]
def r2sG : List Nat := [4, 8, 9, 4, 4, 8, 9, 12, 12, 41, 41, 41]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672052016132]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 37
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb605d8bfa516518f7240facf5d6afa0f3d2db20e7f274a7dcaa443acd1b05fec84bbe91becc5263bbebc898aa92a9bca90ba0d6a869fa09a69388dd98ec44c396742cca95b0734f8f528ef88bd349dd859dcb288325b32f80b37b3d6fd065af6e2d27266d6501a269270b2866aef32f5d45a58f5c81ec1450ee41a2400b2c143708a55a3502bda9313ff8a02d806bf41944854e
  | 5, 0 => 0xddb0cf78da2fe0cab77acba7b229b2e9a90ba0d6a8aa46bba69388dd9877aea990d2d7508c23bb3080b37b3d8009a0d87fefc1c26d6501a26be951bd50ee41a25044673d111e74520d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44440000000202000002020ccc00000ccc030300000303cccc000000030300000303088880000888830000000300
  | 0, 1 => 0x88000000880333300002200cccc000088880330000003300000000ccce22000002220cc000000cc0111100001111
  | 0, 2 => 0xcccc0000808000300000003c0cc0000c0cf23200003232ccc0000000033200000332088880000808332200003322
  | 0, 3 => 0xcccc0000c0c33330000330000000000444700000003000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a50441882c41058b47244141a42446944141944841848c44848b41944142882b41a44a4489074194264194244188204
  | 4, 0, 1 => 0xba44141883641d44146a44f46a44841a68642cc4146a44141c84141a44846882c41890c44890b41a45141c04f46a4244
  | 4, 0, 2 => 0x4883941970141944a41848046a6824
  | 5, 0, 0 => 0x1a4417a81a91050691050a01a448468d220a80691053434882a01882c41a4416281220ad00348488382441500ca20a0ca9105469104ca3488245
  | 5, 0, 1 => 0xd341054691602bb1a4415
  | 6, 0, 0 => 0x1a4414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5308c8df8627f309d8acc420
  | 0, 1 => 0x8c0ff0ffc21f0cf8c8de0533
  | 0, 2 => 0xff8207bdfbdcd30de8ac8fec
  | 0, 3 => 0xff8ff00039c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe66e00199e44e66
  | 0, 1 => 0xe44e44e440191ffe44fe61bb
  | 0, 2 => 0xe00000199fdde00fe6e00fe6
  | 0, 3 => 0xf99fe61bb180
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
  | 4 => 8
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec64f61cea773f6ab1f91fd690d2d7507fefc1c25d674b9b43fba32d1f420c1c
  | 5, 0 => 0x6f5bcf9547453ff3376cf2bb1ab71f56
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (40, 8), (26, 10), (42, 10), (16, 24), (26, 24), (40, 56), (48, 56), (58, 56)]
def r1sG : List Nat := [0, 2, 40, 26, 42, 16, 26, 40, 48, 58]
def r2sG : List Nat := [8, 10, 8, 10, 10, 24, 24, 56, 56, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [64021756119048]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f9fdde4f3974cad2a914f048687ff54453292ae1420264dad1d5f388d1bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a00000001400140014001682800002828000000000005050505a0a0a0a0000000140014001400140202020202020202000050500000505
  | 0, 1 => 0x404000004040000a000a000000000100010001000100080808080808080d05050505050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x35214352c452b14352a4352948521432714351645214432104
  | 5, 0, 0 => 0x35214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x92123da06be52dc96897
  | 0, 1 => 0x248a5258697fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8000f807fe03ff0681f
  | 0, 1 => 0xe001af97e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_60 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 7 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 9), (2, 3), (2, 6), (2, 10), (5, 4), (20, 4), (5, 7), (22, 6), (13, 9), (26, 10), (13, 12), (28, 12), (13, 15), (30, 14), (16, 24), (17, 19), (17, 25), (18, 19), (21, 23), (22, 23), (26, 24), (28, 24), (29, 25), (26, 27), (29, 31), (30, 31)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 5, 20, 5, 22, 13, 26, 13, 28, 13, 30, 16, 17, 17, 18, 21, 22, 26, 28, 29, 26, 29, 30]
def r2sG : List Nat := [4, 8, 3, 9, 3, 6, 10, 4, 4, 7, 6, 9, 10, 12, 12, 15, 14, 24, 19, 25, 19, 23, 23, 24, 24, 25, 27, 31, 31]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 13
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe05b7550d62d35d8cd39c9f0a031119c984c59ce5e2e0e305877a65c4f6731104538f1982515df971a79c0ee1a37d5ef104b8176
  | 6, 0 => 0xea902df2974979bd92b4184b599be9b22c356191258c480e24ae799014e17f6b0ab33ff309e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555ffff0000000f000fffffaaaafff0fff0f0f0f0f0ccccccccaaaaaaaa
  | 0, 1 => 0xffccffccffaaffaafcfcfcfc3333333300005555ff00ff000f0f0f0f00ff00ff
  | 0, 2 => 0xfafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x6104e85208204299406254c36840a61880c53080c42a84102d4ca09d2a45040953040942986209d4c2080aa4188205
  | 6, 0, 0 => 0x6104085329a20818065080c5019410254ca80820633d420818061882050194209d404508205339420818c3508206
  | 7, 0, 0 => 0x6508205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xae9aab9fffd540003c00fffffff8cff0ffc06d87be029a228e0a2caa8c
  | 0, 1 => 0xfe8fe387eb7ea33fe3ffe0b2eeb8f0000039fe07e00093c20fe07e07ff
  | 0, 2 => 0x1b6def8c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc1baf1fff800000280029ffe8a1cff5fff5e1879e878eb2ce9e7c8a1c
  | 0, 1 => 0xfffff3f7fffe97b8ebefea38a698b000baf1fe2fe128f3c30bc07407b5
  | 0, 2 => 0x1e7defbd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 5 => 25
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf990b1abeea19148d759c815d33acc35bb00636cb9b42126a9e72701989ce8d796073ee7906efd648f9570a7887f5fa9878547d77f95d5887e512031694b55f85f84236f5f342b35584d6a3b52b9fb6427b9bfe1266f74b71f16380d007e8751004cc024
  | 6, 0 => 0xe39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c68fd54a877f5dffb962f72036569c8b90564c935634b0cb8f21a8620b202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1020000502102c91020e102000030000106102000040000200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5a82978071054650441232100
  | 6, 0 => 0x1119210111212144000115
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 9), (2, 3), (2, 6), (2, 10), (5, 4), (36, 4), (5, 7), (38, 6), (40, 8), (13, 9), (42, 10), (13, 12), (44, 12), (13, 15), (46, 14), (33, 35), (33, 41), (34, 35), (37, 39), (38, 39), (40, 41), (45, 41), (42, 43), (45, 47), (46, 47)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 5, 36, 5, 38, 40, 13, 42, 13, 44, 13, 46, 33, 33, 34, 37, 38, 40, 45, 42, 45, 46]
def r2sG : List Nat := [4, 8, 3, 9, 3, 6, 10, 4, 4, 7, 6, 8, 9, 10, 12, 12, 15, 14, 35, 41, 35, 39, 39, 41, 41, 43, 47, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [36464306096137, 36481485965353]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 6
  | 5 => 126
  | 6 => 127
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc49f1a8696566306235a8da4f42766e3e4638303d801646
  | 5, 0 => 0x70e557e66e6b327b6c7d25506933e72f66dfd91c66ad5340645f1248611226aa60df69785dc852955c6bcf815bbe45c65b4053b4598e37ee57a8023e555055485393c7d650f0ea96508c88054e8cd18b4e3923d04bfc22cd4a2496634809ea2947d22c02465417d63d723efd3ba04c27371896cc36e4258f3563a481342bc44033fd78e632e5f0242c0d31552ba18ed32b8dcb5d2a1166e8249058792472512423aa6f1a20d9ffae207768a3200db3c71fcc8b361eacaabd1b8af34b1a720e0c1a1aa9541a05d95b181fa3ab1449b93d113be799112f477a110429720f8615460f11f9f70c678d7c0b25f81a0a9c37d00985cd82093047db03ad3179008bdde1
  | 5, 1 => 0xfc6c44a5fc17ed94f3b25455f01a02dfecf8ab4aeb8d48c3e9932b91e7fa08bae231f2e3e0442ca3e0323c69dfff255ddd7ae48adb64239dd83b562ed48c2794d24569e3cdbdb488cd45b705cbdbe981c9d730eac8be01aac0de7469be0a35fbbd5c0f4cbcf9dc1ebc6487bfba4f8cd6b54fd9f8b12c062aaf066e31ad704cb7ac6a68cfab4ae963aa8f13cfaa6ab255a87c1887a871aa27a78c522fa59c9989a35b2e039dbe250499c92088977e2cf192f6779690794929903ffbbe8d6f8c528c1e57d88842abe784545b9f7f884fe47f5a0d1a7ea3af097dd1743d7d37833d75835f4f748c0c62744342ea74329700740f5e8f72b48e73
  | 6, 0 => 0x7fa40e6c7df175d97dd631057dd1743d7d99b6167cb1d1a97c1ba1ea794e7baa78fd1a20759fbe6d73f775a673774c1c71f6c4627167d63b6eef96c16ce5626a6ce020e068ad7a38680be3aa676cd71465e053f8643bcb12626ee82d5f507eba5b816f0f5ac8c95f5971f92e573077e95594154a5014fdb04fc8a2854f36a8fa4dccdb54475aa1ad443e8d71443a21c2414f33eb3b28c1d23adc66a7374878f83654b14c3602a4dc33214405326e65cf315a125c30e710b82f9f757d2ba0e59d2ac1145c2a9fc29f2538f3fb23941d5b235c5f3422e6899a22c0355e1f5500e11eb3ccb41dc192ce0ec2a82d0e7023560d8a786309c790d6053fdb7b03015179
  | 6, 1 => 0xff34a24cfb1f86a4fae0e8cefa8c0fccf4d8388bf1d1b3c9ec8120f5ec497a95eba23452e4de95fbdcbcbfbbd7c2ee4fd628af5acfc0bdb8cf99e309cd6708c2c8a5e75ac640d33dc1e5e1ecc019abdcbfeb6912bd2214a9bcf39d61bb225e2fba9381bdb9c6c625b98a0a69b56b9880b4931f91b37fd439ae962dd4ae4434b4ac6dc0fdaa0e7879a892be35a835d8cba8076183a568b28ba3ae2370a0d98e919fb6d0a99c70c63f9aadbadb99c77b5598fa57c198cbe07996a6f38c96a050c79185cfda9107ddc8903ffbbe90385f25901184769001bed48f55c2028d6f8c528ba6cd8389bd03a7886387fa86e300408663d180865412197fec2077
  | 7, 0 => 0xf2e99ebde9475e4de2354b11ddfd62dfdb303c9fd975ad84d0d157b6cec1e1d5c60785d2bcaa8a54a7be4e76983672416bca2ef067219c700bf0396e058fe465058847cc05616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0af0000a0afffff00000000cccc0000ccccaa550000aa55ff000000ff00f0f00000f0f0dddd00008888555500005555
  | 0, 1 => 0xffaa0000ffaaaa000000aa00005f0000005fa5a50000a5a5f00f0000f00fffff0000000ff0ff0000f0ffaaaa0000aaaa
  | 0, 2 => 0xf0f00000f0ffff00000aaa0fff00000fff0f0000000f000f0fa0000f0fa00ff000000ffdcdc0000dcdcffff0000aaaa
  | 0, 3 => 0x5500000055000a0a00000a0a0f0000000f00ffff0000aaa0000000005555ddcc0000ddcc00000000ffff000f0000000f
  | 0, 4 => 0xffff0000aa00fff000000000ffff0000fafaf0f00000a0a0a0a00000a0a0ffff0000ffaaff000000aa00ff550000ff55
  | 0, 5 => 0x555500000000050500000505fafa0000fafaccdd0000ccddffff0000a0a0cfcc0000cfcccccc0000dddd00000000fff0
  | 0, 6 => 0xf5f50000f5f5fffa00000000ffff00000a0aff500000ff50ffff000000aa000000005f5f005500000055ffa00000ffa0
  | 0, 7 => 0xcdcd0000cdcddddd00000000fff00000ffa0aaa00000aaa0dddd0000ddddaaaa0000a0a0f5f500000000ff5500000000
  | 0, 8 => 0xffff0000f0f0faaa0000faaa00aa000000aa505000005050f0500000f050f5f00000f5f0fffa0000fffafffa0000aaaa
  | 0, 9 => 0xfaf00000faf000f0000000f0ffff0000fff0ffff00005555000000000f0fffff0000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0c28c40c2c2884142428840c1440740c08284406080804
  | 5, 0, 0 => 0xc542883ca40105107548020a20c29c06082885061441736a18182340148150a20ba85105c9195140828830a187851c5d4a96041442902a5028850c4c28824a181822201480f04147286041440d5
  | 5, 0, 1 => 0xca84173aa40105004941825220da9504144285041441832a9c185105d4aa60a211a950a20b995200c2802ea182882e6141051048daa5069028850c542a300a890820a2143200414fa8628144185
  | 5, 0, 2 => 0x2c0c10510a418020a2143150a00ba830a0179754e5410510a1818546b9431528140283041401b5205410500a082802465432d121442860a00b925061401732a1818258214a820a20daab04144125
  | 5, 0, 3 => 0x6a0c2882ea19a020a0159820a209283041443250c0c98510a40aa40a2158020a20ca86041473154e0c10500a082805e4953020a20c2ab060828052a0828032a18105007543020a00c2954c144175
  | 5, 0, 4 => 0x200c10500a1810510614aa60414028606ec0175061442f2ea40182760148030415d28372082805060828836ae01820a0143156e14028a2a082885200c12910ad8a820a2141820a214295041402f5
  | 5, 0, 5 => 0xcb42883aa402882e75431504ec02862adc2885805410510a0c13b00bd4a820a217a90120828850c0c13f10a0c13b7c01483d041442a6061441750c3c10578a1813b004941827600ca8660082805
  | 5, 0, 6 => 0xc0e18500a981820a01432d0a8c92835a1519950c09d8824a70a820a2159830414428304ec41950a20b9d32a181bb105d43038414028a060828850d0410578a401ad0a8d480304ec428612144175
  | 5, 0, 7 => 0x3090a20c2900a20b9252a1442332a1828846614305005cea8606dc2c450c0c12910a184820a01431504ec42902a1442350609d885ea181aa105d5a830414428304edf085
  | 6, 0, 0 => 0xc0c105111580060609d8850c0d6940a218303041441b62018a820a2188035a08288600182882e754315061442360c547820a218006120828850c5410510618806041441260c801820a21830f041441261e0c10510658303041443c6
  | 6, 0, 1 => 0xc0e3020a218815060828860c3c10510399110060828860d04a820a2183030a20b9260cb4105104995860608288606b410510658806060828060c0c2882e798803041441260c3c1820a0183036e08288600181ad0a8d43035a144176
  | 6, 0, 2 => 0xc2882e654010041441258e18185108d929006082886200c105108d83030a2001760c0d6820a01831504144126200c10510018a83041441960040185105d4303041441860018a85108d4315061441760c556820a21830304144316
  | 6, 0, 3 => 0x94181820a018303041444960c0828846498003041441b50040a820a216406061441760008288246541820a21199600187820a3943030a20717690401820a2183020a2001260c0c105004980060a20b925060828800658803041440e6
  | 6, 0, 4 => 0x200c105105d802b0608288500541051065401006082805200c1140a21a390060828860cc01820a218006041441d5001810510614aa6060828860d041820a218315041440060c541820a0181820a2002f60018a85105d40062a502885
  | 6, 0, 5 => 0x200c105106d83030414700606082882e658303041401f6001810500496386041441260c0c10546018003041401959018a820a218303041441e69618a820a218803420828860c5410510398006061401758e18185105d802706082885
  | 6, 0, 6 => 0xc08288251583030414044600198020a2140154c0828850c0c13b10018303041443a60018a820a0163862a082886000c10500bd4315041443c60c08288253191060608288694181820a218303041442e690181820a0183020a20b926
  | 6, 0, 7 => 0x806061441760c0db820a0183035a1442360c3c185105d80060609d805203c1820a2183030a20b9d6200c1240a2183039a08288696181820a219286060828860c801820a018303041401760c0c1140a01a38606082806
  | 7, 0, 0 => 0xc0c10510398006041441250c0c105108d8003041441950c0c105100180060614417500401820a214315060828860c0c105104983035a08288620181820a21830f060828860c0c105105d8006060828050c0c1140a21a38606082886
  | 7, 0, 1 => 0x18a820a21640606082886
  | 8, 0, 0 => 0x606082885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x53d52ffffead00a5224705515573f83f800d63d780ad2ad00ad2ad73
  | 0, 1 => 0xfaffa8c501500005c057f7b17af3d1fd07fffead7fd7fd7ff52d528c
  | 0, 2 => 0x29c287ffe3ff80fe3ff80d03d000d6fd78c07c07ffa52a570fffff8c
  | 0, 3 => 0xa82a80000c000c2802800fffff800000073ad2ac7000152ff01c007f
  | 0, 4 => 0xffffd00fe2ad00fffff8cd63d7805215280fffff8cf83f800fd3fd73
  | 0, 5 => 0xad2ad002902873d6fd78ca522573fffff80ad22c70a5224730015280
  | 0, 6 => 0xff3fff3feead00ffead0cfc3fd00ffeaf8c000007f0500573fa3fa80
  | 0, 7 => 0xad22c73ad2ad00fe3ff805215280ad2ad7352d5280ff2ad00fd2ad00
  | 0, 8 => 0xfffff80d2fd28c02c028c8428500d43d500fe3ff80fefff8cfefff8c
  | 0, 9 => 0xd63d7800600780fffff80ffead73000007fffffd00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc750214ffc0000e772674f8915a9f8bf84ac63c7a1e750214002ede3
  | 0, 1 => 0xffffa5ef89100801405b5c612a42c17c014ffc0014c77c7b5ffd121c
  | 0, 2 => 0x39c385efe91208febffebc03c000c77c7b507407b5e77e7f5ffd121c
  | 0, 3 => 0x2e84239c101c388384affd1208002ede3e77ee76003ffff0140014
  | 0, 4 => 0xffd1008fe80000fffd7bdc610200c610200ffffa5ef891008f8bfdeb
  | 0, 5 => 0x2842fffd7bde7727f5ffd0200fff3e7ee77eff7003ffeb
  | 0, 6 => 0xc63efe3ffc0000ffc101cf8bfdebffc0214002fdff00005a1febfa4a
  | 0, 7 => 0xe772e76e740000febfa4afe91208e77eff7ffd0200c600000f880000
  | 0, 8 => 0xfffc7a1fffd21c0740214002c5a1c03c5a1c63efe3fffffffffd121c
  | 0, 9 => 0xfebd7a906007a1fffffebffeede3000385effff84a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 78 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 78 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 78 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 78 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 192
  | 6 => 244
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7347a05a
  | 5, 0 => 0x6f94e8df6f130c416e01e3476dc805fa6d7b1e896bb704fb67d2b18066c2597b654787446347649761e6571060df4bc75e48c2075daa2d795bcb0d5759ab4699561b35695594154a517a5e2a4ee863a64e69fea14de2cdd94918001e48b2612945c2652e44429369442285243d63db5e3b576e793ac493d5394ce7f238e54dd938e3250f3469d34533e4827f317c3f7c2d74010d2a9fc29f24f04336243386d5230353b722c0355e1e0a5f821dc192ce1d03c1421c90039e1c31690d1bb2d416183d1b92171b592b14b710e011fb318c0ff3439d0e02e0420d5482940cfd36fe0cefb4670acce57208eed56306c80276058fe4650574fe1d04890932026d1125
  | 5, 1 => 0xba9b972aba88da41b9d11321b9844959b7c6decab625d094b5617dcbb46b391db2ff0d51b1ef0574af1d4772adb36b10ad675019acf9a60eacc9e33dabc276abab8006afaa9d39d9a934a971a7a8bf8ba72acd79a662eb6fa578b1b3a4cfe5d7a3927c03a093058a9fbc9ef99cab48e59c7701ca99f9286797ad4e5796e54ac996a6f38c961b4483960f102893fbddea93f463ee93bca5c7938fdca9923e919b9229a02f9185cfda904696a98f6cddfe8f55c2028f2009d18dd36f468c322c8f8c0fe4ea8bfa6e68878ac5ec85cdd6de853ec6d6850708af830310917ed069e97d3d64517a0a1d7d79ea0f3878b5aef6770e328a74b2041f7026a4b6701accd1
  | 5, 2 => 0xffd7ecf4fda943e2fba98d68fa56f156fa23f5bdf69e121ef5ee95caf4d8388bf4051e9bf2e99ebdf2249276f0e9e843f080e746ee82b5e5edd570abea19ed93e8bd0804e77db015e731a5c1e56ab578e43552a9e3d90cbce040bb46df1b5c5eddfd62dfddb8521adc63c2eedbfd3be7daa711a4d98186fad975ad84d808d19dd72e22c5d6413f02d62f346ed44c9f33d37a8644d345045ad2917437d20cff13d18f0d01d1454de0d0c72af7d06ae50acfdcf13bcec1e1d5ce09bedccdf6bb8bcdb4f473cb120c72c6db4152c640d33dc60785d2c355f32dc0734fb0be58c87cbe58a376be20e54fbca2d123bca066bcbc5c9e7bbbdfd1d9bb225e2fbab8519e
  | 6, 0 => 0x45812a0a43aa6ef042c4c11242be05b73f84ea353d84d0243c699caa3b576e793afda52038e425023752c90a36ca86e63645a90035ad773a3370cdf632acd744315e9e002feb7fd12f3d66202d8b4cfd2d532f8b29ce8d8627ff330123f7e92422bc7a4a2213291f21de4b0821c360112037d4601f7033c91e8492181db20a241bb76bd81bb2d4161bab377d1b845cce19fcdcbd1720d1bf14bc681a14abc546137fdc2e12a2c9fe12550207117b9b0a115886ef0ffda3820f7bb9480f49110e0f1d1a690c020c170bf0396e0a53b1a809e86dfb09bd6021097b2278090c8e6e06a6168f068eb50b06619de20641460f0628cfec05427a1e0514ee4f0352024a
  | 6, 1 => 0x8db76d598cca83998bed52b38b0d15b98aafbc5e8a37eba78a2872cb8a25308787659d58870a39e1855cdd6b84db3f7782e9254a81ed1ea1819f81f980538a1c7ffebd7f7f841ff87f3856a27d448c217c3a39737b0c15be7a2ae74279ea0f3878c299417855a13877c0b9cb76c9c3f57620d9db733781896e9aaffb6dfce96c6d13ab906ccdcd166a6fe8176975341167a88b0a66e558d16619a1636199633c60e5074d604338f95fee8cf75ec168625e850c2e5e2afcce5a6d65e85916ad9958329c1156070c5f55d9e04750ae33c74ff25d8b4f45f8dd4d81105f4c7768a74b8a6aaa49ad0c0e4970cc8e4617139e460f770545e89c5645dc8d8145bacdb1
  | 6, 2 => 0xd2ad1fe8d0d157b6d08351f3cfd813ffcf73437fcf0cd2a7cef53eedcd74d86bcc8bca60cc709d48caa52767c9f2c3e5c71db7fcc6b8e77cc6644f4ec6174aa0c38269b2c13068fdbfd1519dbde13e27bdcaf761bd1a7810bb9986d2ba05fa9ab942854cb83c4765b79f8e82b784616ab751b9acb716f59ab6522288b2fcac0fb0165ac6ae5961f2ae223ad8ac515e29ab087c5aa8640d78a848e060a82e3c32a7be4e76a7a8cba9a3e855aea3abdce0a3a686d7a37fac289fa9b1759f8e845d9e1212839dfb7ec59db35b619d0893a998f2bb2898c5d9dc96ac9161958f6af2934b6f3192c26ce39263eed790d8e7458fc505a88f6d2d8d8ebfa1028e8afcb8
  | 6, 3 => 0xff6a4dfefe6d716efd811e5cfd31b98dfa629f43fa4cf9fdfa30de8bf8583ac2f71d06d6f6d4dcd0f69f542df5a92930f4205290f3ffd0e7f3adac55f39b0067f34f8eabf1ebed43f1532c50f0e9e843efb05c7bef989d35ee03d179ed3fa77eeb7fc965eb07a135eaf55d81e8457dafe7827e65e6f44767e4e4d186e3f90e85e35cd0e7e34654cee23b017ee1e8a0f2e14790c3df321008df16e2f0df139509deaec489de5a4849dd60eb97dc2a7583da976febda270f2ed8bda17ad70574bbd6b34f7ad4683e24d3ae3228d2cd7a05
  | 7, 0 => 0xec19ac9cd37ae575cb56f506a2db35a48151f4be7f3856a27bde9db2578aea25517a5e2a3f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d04
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x429824040603880902051012040e20260814404810188098220901304812026080c4040000000d0a201011440a2020019220641100809200310100000005000042060003840c00010812048020200000004850088080005081b0402202000000030031480922201010080e2028010a40400000011a04290100000000
  | 1 => 0x80204002104080062881000061020010a204002044080007081000c110200082204410088090a209011040a202680044044103880882031010080a202609004040201880a0a6090134480202688804048503880902011010488520284982404850188090a421010280e20242902405012148080c05101048c1202
  | 2 => 0x20040800648810000a102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2254a130e3411216443901e3838d181c08b14084880e18105080c101
  | 5, 1 => 0x2e40d19205448230448172808a022c08587200c1022434790163c80d
  | 5, 2 => 0x2055287407c3a44608982223110f124d082407cf1b3a2cb1c1c2491b
  | 5, 3 => 0x320820c5e381162c8572d3c1d6021e1cdab54208a950407a74c5c40f
  | 5, 4 => 0x582cb902029a2b54cc41f22799281e4d30240c52b0407d216201c782
  | 5, 5 => 0x42999f6c08b0d2ca92b3165811360d411b08a9416483c2824cb9201
  | 6, 0 => 0x7e35f3d7209e102c25c961a41dbc76e1e162c346bb1ae1d0d16e5c37
  | 6, 1 => 0x1c58590164038b04ec11312edd8b042cb167b04b4084f070d82e6040
  | 6, 2 => 0x1e0813926f01021ef013c2ce09907ae059604403bc1a4078d7cf43bb
  | 6, 3 => 0x12dc3bb2ce48022c5881076e210716f1cba0500b16762df3880e0140
  | 6, 4 => 0x2cdc5b82c25e1080e813b0e58b38742c6c00458b0d16083b87042002
  | 6, 5 => 0x7835d3c7838b3826ec73870e03bc042c4c02c083bf2c3474020586b9
  | 6, 6 => 0xee46bb2cdde402035e130409c402c3c6c08041cb816e5b822058b3b
  | 6, 7 => 0x8208b3b165a04282ec7b980ede3b1641f96
  | 7, 0 => 0x162c596165858b162c58b1658b0b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 126 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 126 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 127 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 4, 20)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (2, 3), (2, 10), (40, 8), (26, 10), (42, 10), (16, 24), (17, 19), (17, 25), (18, 19), (26, 24), (26, 27), (33, 35), (33, 41), (34, 35), (40, 41), (40, 56), (42, 43), (48, 56), (49, 51), (49, 57), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 40, 26, 42, 16, 17, 17, 18, 26, 26, 33, 33, 34, 40, 40, 42, 48, 49, 49, 50, 58, 58]
def r2sG : List Nat := [8, 3, 9, 3, 10, 8, 10, 10, 24, 19, 25, 19, 24, 27, 35, 41, 35, 41, 56, 43, 56, 51, 57, 51, 56, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44190952719145]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | 4 => 27
  | 5 => 579
  | 6 => 389
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x52399ac73bde10aa
  | 4, 0 => 0xf72d4eacefa4f3a0e504b41ce336cc89e2894758dc83d749d7c05570c8276154bed805bcb91d0b0fb03de4319e3a6b4697375a6996b16bb4801312937adf2b797156ff1b700ebbbf6e6b5eb36396ab394dfdb0e545864800429d1bb933bb6f47324e0cb33031337911e0c6fb
  | 5, 0 => 0x19f4451519a9b40a19308bb1190417a518d037ee1800d78a1799d748178afa661757531117300b3717275d071717e8fc16e1e888167381c4164e919914dac1cf14c0bc2f145186d9141180dc13e1160c13bbbb0a1371d8e612e67a5c12b8e4d412481e55101d92e50fb50d6c0faf2cc70ec24c770e86fb8f0df2d9a50db4d2390cba8aac0b7b35cd0b5e14230b56a0a70b3d53220b139b950a598b970a53fb940a21b20109dc16330970e87a096a712208edb31d0818402307e295680799491b076bba9906799a120658de2f0617f9ec053ff4f804b456a2049fcd9d03fa4e11035d8cc502b60a5f0260efbc020147a000fc3d78008219980032d2e80023559f
  | 5, 1 => 0x3aab3fae3a5f78bd39ce784a39665497393bbe96390d231e3900c59338e480bd38239e01376fd85836ba2bea3699a45935ffc4ef353afde2338667e632f551bc32f20146329a2e743221364631a80ded30e2911830c6c19f3099e08e3087fd1a303f91be2f43d1df2edebd8c2eb6d5132dff281d2d5d16012d4057e32c2104282bba153d2ab3e8a22a3a5d152a2d612729de22a2299a0c3a29036ed628ed2db828e935ec285c392027c49a6227882bf8265cfea02657cd2e25b7e1c1254caf4d24b0417d24aea4fd24363f9423980580219b43c7210edb5c2034db11200fbcca1fd607a41ed770c41ecd4bc31e54090a1e43c5491df6bcaf1d52c14f1cc85bd8
  | 5, 2 => 0x58e68e065740e1e457319b1d55fc498455bdf224556ba3f05567b44754ed0647536ec4a8536bac1a535d1e7952f21bb6524b7d2951b6c718518c08df517b5eb35150db2750c12a9d5034b3545027bbbb4fccf8284f6356314e94c4684e3ba69b4e02ddff4ca6f86a4c5b2bd94b316cec4ab779ef4a42bc5c49dda64347e10c914788fba1464b69f74603a9e64586913d456cc65d44f886f044c84be044c40fa443a850314357125c4350466f43382a504281d5cb424fa239421f50a940fa423340c24cda4088c4f740677a1a3fd7f2e13f0e1c763ecea9d93e6dafed3dd61a693d8a7e9e3d721ea33d4c0fd53cdfc6363ca336f73c475be73c092f6f3b5d3415
  | 5, 3 => 0x704288986fb0c1ab6f2cf4196f02bcd46eca8d4e6ec1b7f26e76d6a36e4ac80b6dd9123d6dba13096d87d6b86c8af35c6bfedd6d6b3e2fe96aa2108f6a55b6486a0d260b696d2e31690212fa68a4bde06873b3e667fe672b6779bd42670c46a466cd573466c699eb66878c34663ac2986561471c64e4939764b71dab64a80a966442f6436413367464049ee363d4a8d962834fb461d7a7e6619488de6183fb34614bb4fc6083e08f5ffc89cf5f4129f95ed071215e75b30c5e51666f5e4d6ea35d4ec15c5cea16825c82100b5c10f2625bf94e4c5bafac8c5b9f5fbe5b8025f35b794efd5afe59c75ae752165ab0e8045a5b57505a5950b75a29449c595a008b
  | 5, 4 => 0x8d9b89558d3165ae8d25201e8d13fd868cff25338cb380168b222adb8ac66b4d8a9892ce8a2fb92289f419f1899bcdb789451c1e8903d14a88d2fd5f88297e75876cdbd486df976a86dc2e9486aef4018587c49284c78ee88469bcaa837fe5368330e103825e808c82042e6781f65c7581c173278192d85a81105a1b80bc23ed7fa29d8e7f7fb8ca7f460d977f28ebed7ece82187e83cfa67e214e5f7e02ae4e7daeae6a7d390aa47cd3e2677bf4df697be5c4357b67e29d7a2f5a5a79133a8a78b47f26789c630777523f4c765a7387762bc7867625229b75ecfdae75205e647431b4ad736d5709725fdccb723e4eb8715fb287715d64c870f7a35970bcdca1
  | 5, 5 => 0xa952a3d9a80cf89fa7cfb494a786c670a6f5d577a6c02986a68baa21a63a26eda5c2ec18a558b22ba52cacafa3db0f5aa3ceff7ea2ad570ea2a7909fa26effaea18680f7a127edcba086af0fa07b4c54a0658d93a026c5629fcf81cd9e9636349e7984d39e7970fa9e3d16699df174889cf470fd9cc5ec3b9cbbc73a9cb7cf6e9c4ef9639c2a9dee9bebc4eb9ab093ba9a5e8b809a27d66a99c5d6cd991b48cf98f4c05b98efb2e298dddfa39785be6197727b58968af2159653187f95dfbc9395a7145e94f86ad394a929b2944d685992b586b19207d32f91ea83cf9179596a91752b1991715b76915a50209113e54390e45eaa90d4f5d3904a863a8da5182c
  | 5, 6 => 0xc649a212c59710cbc59660eec546bf66c4034cd6c3dac855c38cbed8c331efb3c2b16a26c217b8cdc16eb390c16c6460c04ea3f9bfe79ef2bfddce8dbfc9a4c9bfb7ce64bf3c74d8bf1d3586bf00066ebe1ab3f8bdffdea6bda87e0dbcbd2550bbe54403bb78fa15baebfd49badb6f9fbac61f82b9cdf561b9bd3035b99f2b1db864a414b7eb7bbbb7a96b8fb775c044b74de21ab706c3d2b6fcef40b6c4a67fb61e3bbbb5ea2873b5b75e8bb50b8a3fb48d24a4b432bacfb3b99276b292bd3ab1d262d3b1591820b0e3cd33b070bd21ae9280b9ae8a95bcad34ee19ad32a242ac94c2e0abf23783ab895b52ab6370f4ab4b065baafeb241a98427cda96f1a36
  | 5, 7 => 0xe3214df4e296daf9e2457025e22f5465e1f31a5ae1cc03b7df26707edee86084dead4825de71ae6fddd7fdd5ddc13115dd8241a5dd0fde50dcb9da37dc3fe1e6dc3bea1adac67442da5625b6da4af410d9eeee11d9ad533fd97fc8e3d922c2d8d91be07fd89f637bd88c9257d832a9c9d7d33865d677e492d5e303f2d5957919d5201694d43348dcd3ddbd8ad2e5a680d2d3d01bd21d34e1d2050a49d1b3321ad1a6ffc1d15eb9ecd0fd7416d020af71cfe93a7bcf4ebf75ced81dd1cecec509cd430eaccc9b5bfecc394b64cbf15976cbef2acccbb75136cb9089bccb6fa79eca5a6358c9d3da86c989d740c91fe863c8d85f2dc786b2a1c6dca62cc6d5942d
  | 5, 8 => 0xff168ecdfe84211afe4531aafde9f344fd911905fd8660c1fcf204d7fcee41ddfc40dee3fbdb89e6fb64177ffad58c1cfa5ffa0cfa5da567f95fc6c5f9529c5cf94f825cf94df060f945d06af8c01b92f6d09d17f6ab06e5f611636af549de8df52ddd80f4d6245ef3ef1e10f3713710f33fddb5f2f80069f29d1b9af223f341f1fdc128f1936a3ff1798634f0dd32ccf04176efef8c025aee65425eee135212edfa3224eda7374ced66f5c7ed4fb472ed0b6e7cec3ec48fec338bedea8e91b8ea06df1dea0025f7e97dba26e964a77ce924d425e889f058e79f9631e6c8c43ee5fcf6d5e5d4f5d8e55c07f1e494d43de41ed2e0e37b9975e36eefd3e342e258
  | 5, 9 => 0xffc1f434ffaa1e4fff9600c4
  | 6, 0 => 0x295980a828ec0a7027a96b34272849dc270ebb5125f664522432575c2418405d240767322397bb572360fa392313ceb721c98ad1214ab403210d04522092ca611f67255c1f65d2121d328cd31c311d641c2b91e01bc5544f1bad76361afd6b9b1a7060ed1a6da0de19da406219b816801757531116d7f0e015ba0beb1589951915862d3b1550288014ecd21f134e83c41227ae88111f25531090bc16104786800fd568ce0ed2da210e6d31dd0e5af45c0ac489600a625f7c09e8addb093102920910a65208b4e6c407e169e406c178d606b4a15706a72c5f0657c98504debd0d04ce12e103b10fe60387678202ba013b02b60a5f029e0a3400e4e48900667d72
  | 6, 1 => 0x51be7225519c681a518fca975096e820501b7105500c6cf84fc16e244fa1ad914c2eb4744bc13e3c4b7aca9c4a5987c14a002b7b49dda64349a5ccad493f3d6244c40fa443e5a6ea4323104942ab3da941a37f5041778be0400634443f6af7753f6479383ea163cb3e191f7b3d5622633d45a29b3cee81e53c55fb053c342c303a9ef4f83983e33f396d0f6e38da78c038c9eb16385ec8e5380242eb3794ccb3378eeb793746d54d370558ab34996d143483af6e32f551bc327ba01b3221364631a80ded308138b12fab22d72f4793972efef5dc2d2ec19c2d1c09af2cc19fda2c76ecd02c72e1272c4877812b7939922adb6a2a2ab4762929bb962c2977d6c9
  | 6, 2 => 0x7990861f795292f67753fbaf76ae9709766ca3b674bf188e7493c4e07407ca1a734caeea734c406c731c58f7730a829271f4eae17010d4096ecbae436dc3019c6dbcc28b6d380ad06cf1a4796c842e416b7b97566b7825c16b3e2fe96b26dd0e69e39a5d696d0a1368b6b4d4684203936839584a672e3a69670c46a465de997d6471f464640fd9c663c3714f62f5f89a61acb038608556705f7c54dd5f4ab62b5edd3ff35e63dae35e51666f5e119dbf5dd032dd5cf4d2525cd6dbfb5bafac8c5af908cd5a1c09195921b8ea58f63c6558f1d00358550ce05777458f56fd873c566cef41564af92d55c1b3dc54a8fd25545ec2f553660379523241d651cc3901
  | 6, 3 => 0xac86a2daac2d6267ac119fa2aac65e3aaa1a58f5a967b509a828d88ca745ba1ea64ab497a60b8ae6a5a38837a576a76fa3fb27aaa3f04d9fa30732c0a162d51ba15648f7a01711039ddfe2209d544d899d1f6fec98b6b74b968af44e961dd6119545ce88949eeb84942a331093b22b1592e607d592590b09921a1b9991fffc539113e54390d4f5d3903d756d8f8041d08d9da83e8d6399e48ca065e78c7577068be91fc38bdf46858b8e711089405ad98850daf3883e11d28747e98185c4d6708587c4928557603884125e4a812576f38114018c807c05e37f60166a7ebb14a77db7c2577c729c917bb003667b7480207b1542957adef91e7a2f5a5a7a230fa4
  | 6, 4 => 0xda23181fd9ec5d2dd89f637bd7f7b97cd75659a8d6e04b7ad6dc53aed5fe7452d57ca830d579ca03d50c53cbd4ec02b3d3d117a3d33fcd0fd2b6a518d22eb2add0fd7416d0fbbdb5d0c36bd4cf7a8456ce1d5439ce10085dccbee9cecc833fdfcc1fe4aaca1aedeac97e0056c91fe863c8ca8e87c84a408cc72c658fc6d05b76c60e5da7c59e75ecc3c051f7c3999031c25562b8c1a9de74c1458dd3c0b515ecc03d848abffd4df6bff5ee17bf67a6ecbeb0c851bd4cc0b8bcbd2550bb78fa15baebfd49ba0393cdb99e7f7ab960281ab6520438b5f0be62b3a8f7dab2a3e9edb120fa2db0e3cd33b038cdb0b00c713baf39fffdaea3e454aca5508aac88a463
  | 6, 5 => 0xfdd207b7fd5673f3fd1d9b12fc9147a8fc34942dfc08e99cfba20aa8fb02aea3fa4cc9e4fa4b37e8f9565e14f9248aaef6a2fa9df68ade7ef6194ea3f61500dbf5a25667f3db7925f33df63bf1474e22f0dd32ccefa8af33eec460d1ee82f3c0ee6432c6edede76eecbc01e4ecb908c5ebb17d13eb76522feaddddefeac8395dea796ed3ea5b5c9bea01995be8c92918e85e9caae7ec2142e7d2a1e4e7934b7be6f491ece63fe7e1e5ece2a2e59d0667e519d867e4fac21be3671ea8e296860de23171bae1f31a5ae17805f1e07db412e021f484dfc8d668def1b4d8de2e8696ddc13115dd36efa1dceac13fdc502ae6dc3fe1e6dc3bea1adc3b20a1db2cfe62
  | 6, 6 => 0xff8168a2ff7f26a1fe8d4fd5fe84211afe78a72a
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafcf7e460ebc079af2bb341e12b5f0be62a967b5099d544d899545ce889374a8b29113e54382cd38847d6da2187c729c917a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc033d56226338da78c0104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000c0c0c0c0c0c0c0ca0a0a0a0a0a0f0af000f000f000f00c0c0d0d0c0c0808f000a000f000f00c0c08080c0c0808a0a0a0a0a0a0a0a
  | 0, 1 => 0xf000f000f0000000000f0000000f00f0f0a0a0f0f0a0af0f000000000f0ff0f0f0f0000000030c030c030c030cf000a000f000a0000000000f000f00
  | 0, 2 => 0x50500000505f0f0f0f0f0f0000303020203030202a0a0f0f0a0a0a0ac030c030c030c030000f0f00000000f0f0f0f0f0f0a0ac0c0d0d0c0c0d0d
  | 0, 3 => 0xf000f00000f000ff0f0a0a0f0f0f0fb0b0a0a0b0b0a0a303030303030303f0f0f0f000f000fc0c0f0c0c0c0f0cf0000000f000000a000a000f000f00
  | 0, 4 => 0xf0f000000000000f0f000f0f0f000ff00000f0f00000fc0c0c0c03030303a0a0a0a0a0a0f0f000050500000000c0c03030c0c0303f0f00000f0f0f0f
  | 0, 5 => 0xf000f0000000000f0c0f080f0c0f08f0c0f0c0f0c0f0cc000c000c000c00f000f000f000a00f0c00000f0c000050505050505050500f000f000f000f
  | 0, 6 => 0xf0a0f0a00000000c080c080c080c080000000000f000f0000f0f00000f0f00000000f0f0f0ff000c000f000c00005000505050505c0c00000c0c0000
  | 0, 7 => 0xf0f0c0c0f0f0808f0f00000c0c0000f0f0f0f0a0a0a0af0f0c0c0f0f0000003000300030003f0f0f000f0f0000f0f0f0a0f0f0a0af0f0f0f0f0f000f
  | 0, 8 => 0xf0f0f0f0c0c0c0cc0c0c0c00000000a0a0f0f0a0a0f0f00f0f0f000f0f0fa0a0a0a08080808f0f0f0f0c0c0808f0f0f0f0f000a00c0c000c0c0c000c
  | 0, 9 => 0x30f030f030f030fc0c0c0c0c0c0000f0f0c0c0f0f0c0cf0f0f0f0f000f00f0f00000f000000a0a0a0a0b0b0b0bf0f0f0f0f000000c0c0c080c0c0c08
  | 0, 10 => 0xc0d0c0d0c0d0c0d0000f0f00000a0af0f0f0a0a0a0a0a000000000000f0ff0c0f0c0f080f08303000003030000f0c0c0c0f0c0c0cb0b0b0b0b0b0b0b
  | 0, 11 => 0xf0f0a0a00000000000000f00000f0ff0f00000f0a0000f0f0f0f0a0f0a0f0000f0000000000f0f0e0e0f0f0e0ef0f0f000f0f0f00f0f0f0f000c000c
  | 0, 12 => 0xf0c0f0c00000000c0f000f0c0f000fa0a0a0a0f0a0f0af0f0a0a0c0c0808f0f0f0f0f0a0a0ac0c0c0c0c0c0808000000f0000000f0030003000f000f
  | 0, 13 => 0xa080a080a080a08a0a0a0a0a0a08080000000000f0f0ff0c0f0c0f000f0000f000f0f0f0f0ff0a00000f0a0000f0300000f030000f000f000c000000
  | 0, 14 => 0xf0f0f0f0f0f0f00f0f00000a0a0000f0c0f000c0c0000303070703030707f0c0f0c0a080a08a080a0808080808c0808080c080808f0f0f0000000000
  | 0, 15 => 0xf0f00000f0f0505c0c0c0c0c080c08f0f00000f0f000ff000f000a000a00f0f00030f0f0003f0c0f000f0c0f00f0f0f0f0000000fa0a0a0a0f0f0f0f
  | 1, 0 => 0xf0f00000f0f0f00000000005050505f0000000f0f0f0ff0f00000e0e0000f0f0a0f0f0f0a0f000000005000500f0a0a0a0f0a0a0af0f0f0f00050005
  | 1, 1 => 0xf0f0f0a0f0f0f0af0f0f0a0f0f0000e0a0e0a0e0a0e0af0a0f0a0f0a0a0af0a0f0a0a0a0a0ae000e000e000e00f0f00050f0f0005f0f0c000f0f0c00
  | 1, 2 => 0xf0f000f0f0f0000f0a0f0a0f0a00000000f0f00000f00504050405040504f0f0f0f0e0e0a0af0c0f0000000000000030300000303f0f000c0f0f000c
  | 1, 3 => 0xc0c0c0c0c000c0030703070307030750505050404040400f0000000f0000f0f00000f0f0303000000000000505f0f0f0a00000000f0f0f0f0c0c0000
  | 1, 4 => 0xf0f0f0c0f0f0000000030300000f0ff000c000f000000f0c0f0c0f0c0000c0f0c0f0c0f0c0f00c000c000c000ca000f000a000f0000f000f00000000
  | 1, 5 => 0x3030f0ff0f0a0a0a0a0a0aa0b0a0b0a0b0a0bf0f03030f0f0303f0f0f0f00030003f0f0f0f0f0f0c0c0000f0f00000c0cf0f0f0f0f0a0f0a
  | 1, 6 => 0xc0f0c0f000f000f00005000000050000000000f0f0f00f030f0300000000f0f0a0a0f000a0000f000f050f050ff0c00000c0c0000000000003030303
  | 1, 7 => 0xf0a00000f0af0c0f0c0f0c0f00f0c0a080f0c0a08f0f0a0a0f0a0a0af0f0e0e0f0f0a0af0f0a0a0e0e0a0af0f0f000f0f0a0000000000f0a0f0a
  | 1, 8 => 0x300030003000300f0f0c0c0c0c0c0c00f050f000f050fc0c0c000c0c0c00f0c0c0c0f000000003000f0003000ff0f0f0f03030000f0000000f000f00
  | 1, 9 => 0xf0c00000f0c302030203020302c0c0c0c08080808f0f0f0f03030303303030300000000f0e0a0a0f0e0a0af0f0f0f000f0000f030f030f030f03
  | 1, 10 => 0xf0c00000f000000a0a0f0a0a0a0f0a00f000f000f0f0ff0e0f0e0a0a0a0a0000c0c00000c0cf0f0f000a0a0a00f0f0f0f0e0e0e0e00000000f0c0f0c
  | 1, 11 => 0xf0f0f0f0c000c00f0a0f0a0f0a0f0a00000000f0f000000000000c0c0c0cf0e0f0e0f0e0f0ef0f0f0c0f0f0f0c005050500050505000000000000f00
  | 1, 12 => 0xe0e0e0e0a0a0a0ae0e0a0a0e0e0a0aa0f0a0f0a0f0a0ff0f0f000f000f00f000f000c000c00f0c0f0c0c0c0c0cf0f0f0f0f0c0f0ce0e0e0e0e0e0e0e
  | 1, 13 => 0x101010101010101005000500050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4030030201003
  | 4, 0, 0 => 0x16041d1c41b090600416041a0041906001840406141741604001540d04061440b07130040401001241104100040f06000e40d02060040c04060040b07000a4090600084070406054
  | 4, 0, 1 => 0x110400154260f060040b25060040704240040d04062340401002240b0421004160410004200401004071f060041e0401004
  | 5, 0, 0 => 0x73704360050b043600345072f06003551626040600504062934335160432060050d040f060050704060031520040630005042f19060050b072e060050b2d2a2c0050d042b060050b2a04062951b26060028527040f06005
  | 5, 0, 1 => 0xb0d041000542070401005110704001c53d260600285410d04060050b260440005070406290853d3f04060050b3e04062953d3c04060050b072c003b53a0704001c51b060028345390d0406005380704060051607001c285
  | 5, 0, 2 => 0xb262d06005160d04010053d060028345042f0600175473c040600511040906005070f0600285042f064500520070406295490419062950b0704480050b060028175470446003450b0645002850b04001c4450b040643345
  | 5, 0, 3 => 0x4d040600545040600120e504001c341253d0753060050b0406451751604001c525420d04060050b041000175072f0600285495104060050b0d04065050b072d004f54707044e0050b4d04010054c4b2f060050b0704064a5
  | 5, 0, 4 => 0x70406005e51b0d04060053d5d04060055c070600285040600345b504060044335115a04060053d59190600504060034085580706002850b2606292851b0419060050b070457005070406005650b3c040629555070406005
  | 5, 0, 5 => 0x42f06293453d070462005162706002853a0419060050b190600615164d044e0050b0706006050b2604001c50419001c33516190600285200406003450b062928345110704010053d4d04300050b5f0401005164d04001c5
  | 5, 0, 6 => 0xb076606005073704001c50b0406000e50b04001c34507040665005072d2c003354d040f060053a0d04060050b6404060050d04001c335490704001c5160d060028511270406005110704620056307040600511041906005
  | 5, 0, 7 => 0x70406295450b0704710050b4d0430295700704001c5160704066f5160704066e5041906006d53d076c060050704001c6b5376a0406005072d672c0050b6904001c507046806005076704062950b5919062951b070600285
  | 5, 0, 8 => 0x11070600285070478001c50b2a04066f577070f06005117604060053a0706002850b2d192c0050b07044000507001c283350b041a0034511040600175077504060050b0d0400745077304060052604060033507042f06725
  | 5, 0, 9 => 0x42f060044549810406005160704291c5800704060057f0704060050b07047e0050b0d2d2c005040600343350b7d04060050b06004428507047c001c50704001c1250b7b04060050b077a001c50b07040015579070406005
  | 5, 0, 10 => 0x7040f06295597019060054c072f001c50406003454504851906005042f19001c5060028341253d8404060050b8306002850b0401003450b076c062950b19001c285670406003450d0401003350704060008507040600825
  | 5, 0, 11 => 0x41906006b5072d2f2c00538260600285490d04060050d042f001c5077a06003350b072d8d005078c0406005078b04001c50b072d8a005370419060050b89040600516880406005870704060050b0d001c2850704001c865
  | 5, 0, 12 => 0xb3f0406005077a92060053a4d04060050b07046f1c5160406000e50b0704001c5070406230051604001c3450b0430009150b9004060050b8f0906005164d06002850b59090600516070436005700419060058e070406005
  | 5, 0, 13 => 0x49070600285047c1906005072f001c2850b0d04501c526042f060050b6c0600345160704064354707044643504190678005700d04060050b0704069450d0406006b593070406005114d04060050b26060028519060028335
  | 5, 0, 14 => 0xb072e010050b0d7a060050b072d3600516270406295990d0406005073706002850b07041a0050b060028345040f060034516041906295980704001c50b970600285079604060054c077c060050b0406009550d060028335
  | 5, 0, 15 => 0xb9b0406005070406009a50704066f3350b07041d1c5700706002850406000e5b50b4b04001c53d04060044516510406005115f04060050706006b2850b0d01002850b075306005042f06003450b2d06000e50d040600125
  | 5, 1, 0 => 0x77c0600285070600281254c0d2f060050b0704069d50b0d2e060053d0419001c507067800285076704066f58b041906005473e04460050b3e0406435041906008651b0704062950b2606009c54c2f19060050d042f01005
  | 5, 1, 1 => 0x1b07001c2851b070600a05420d0401005110d04001c50b04001c0e50b072d9f0051b2604060053d072d2c0050b0704620053a0704062950b0419066f50704291c335077a2f0600516070629285070406005450b0704009e5
  | 5, 1, 2 => 0x59070f06005070600288651b040600345163c0406005160704001c52f1906002850b0704431c50b0d04480050b07a300a25072d06000850b6a0436005494d04060050b0406294454b040600335070406001850b040600a15
  | 5, 1, 3 => 0x1604090600507042b060050b2640002850b040600a65040629341250b2a04001c50d2f06002853d07001c2850b041a000e50b04a506005380706002850b0419291c53d26040600507a40406005078b060028516260600285
  | 5, 1, 4 => 0x7042f066f5a8077c0600511040600345390704060053a040600345a70704060050406000e3350b072d2c2950b07066f28504001c34335638104060050b0706002851606002834507040f0600507043600335980d0406005
  | 5, 1, 5 => 0x490419001c51b07a3060059807060028563041906005165a0406005110d040100520040600545164d0406295aa07044e0050b0704100050b07042c6f507040643335410704060050704001c0850b3e04001c50b040600a95
  | 5, 1, 6 => 0x5c070406005110d0462005160704010050bac04005251b1906002851b072f060052a040600335ab070406005200704001c50b8104710050b07291c2850b04193600516810406005580704060050b26040629504190629335
  | 5, 1, 7 => 0x7040600af54b042f060050b041971005160704620050b2d2c003451b0d060028516ae040600547041946005672a04060050b070406ad50b0419064350b4b060028542070406005490704062953d077a0600507042f291c5
  | 5, 1, 8 => 0x7b404001c5070629283351b0704060050b0409001c50bb3040600507040600b25700704062950b6a04001c5470d0446005070406296b53d190600285b1042f0600507044600b050b26001c2850b3c04001c53e040600335
  | 5, 1, 9 => 0x42f06000e5042f001c3450b040600b651604060017504190600085070406291251e0d040600507042f360050b077a062950b0d040015516076c0600507040600b55110d06002850b0600280e50b001c283450b073600285
  | 5, 1, 10 => 0xb5919001c520041906005040614003450b1906292852606002833507042f064350d0406000853a070406005370406003450704001c3351607060028547074600285160406009150b0706432850b07b706005984d0406005
  | 5, 1, 11 => 0x2a042f060050d2004060050bbb04060050bba04060054c072f06295b907040600504090600335042f1906295700406003450b2a06002850406006b345076704001c56a0406003350b07400028507040600b850b8104001c5
  | 5, 1, 12 => 0xb040600bf5047c06003450b07be060050b830406005070600280850b3e0600285070406006d50b0409010050bbd0406005040678003450bbc04060050b0419001c50b0704007450b26a3060050704001c54506002834335
  | 5, 1, 13 => 0x38260406005070406788652007060028581040600335591906003350bc304060054c0b0906005491906002850b070600c250b072d2c6f50b072d2c005c10704001c53e042f06005160406293450704c0060053d4b0406005
  | 5, 1, 14 => 0x419060033504060034865980704062950b04001c1750b0704306f50b040600c554c2f06003450b0445001c54d043000335164d04060050b076c001c50b5a0401005072f0629285070401003350b2619060050b072dc4005
  | 5, 1, 15 => 0xc90706002850b6a06002850b4b04062956704190600507042f001c50b07c800c753d0406000e50b3c06002853d04001c34516c604060050b0d2e010050b07001c28507040f001c50b9006002858b0406003450b260406005
  | 5, 2, 0 => 0x42f0906005cc070400cb5270406005451b072d06005070406140050d670406005041906005456a042f060050b2704010050b0906002850b04066f345262f06002850b0419010050d0406009a50bca04060050d040600225
  | 5, 2, 1 => 0x3d07047e005d20704060050b0d046200507060028335d10704cd00507040600d050b040600cf5040600172250d0406005450b070400ce5040600173352f0600283453d2a04060050406450033541040906005470704cd005
  | 5, 2, 2 => 0xb6c1906005592f1906005470704462950b070100285076706002853d3e04060051607be060050b0401001750b810600285162704001c5040600345651b07062928504060012d35160419001c50b0406290e50b04291c345
  | 5, 2, 3 => 0x4c070f060050b190600285040f19060050b040600d951b0704001c507040600d8507042f010050b6cd706005070600285450b0406d60050b4d300028516072d2c00507040600d5507d4040600581042f06005160d04001c5
  | 5, 2, 4 => 0xb4d044e0050b0d6c060054d042f30005
  | 6, 0, 0 => 0xd042f06005003d0704001c50b070430001c600078b04060050b070406293360bda0704060060b07040600d36000b0d060028500070406008650d07042f06006004c072f060050b040600340e600042f19060050b072d04001c63d0b04190600607042f062c006
  | 6, 0, 1 => 0x3d0b0706002860b070406cd0060704060033dd60b0406001c3460b07040636006470b0d04060063d07040646006160b0704060060b07040600b0600160406003450704060033dc60b07db0406006470b0419060061b0b070600286110b0d04060064d07040600336
  | 6, 0, 2 => 0xaa0b070406006470b0706002860b4d0d04060060b04060034336000b0704291c5a80b070406006072d670406006070406300033647070406460063a07042f0600600980704060053d07042f0600600072f06002850b4d041906006072d040600336164c070406006
  | 6, 0, 3 => 0x16070406002861607de04060060b0704069f0063d0704062c006490b0419060063d072704060064c0b072d060063d070419060060b070406462964707042f060060b2d0419060060b88070406006000b4b04060050b070406000863d590704060060b07de0436006
  | 6, 0, 4 => 0xb04001c345000b0704360054d07042f0600600070406293350b0d0406300060b07042f06296110d0704060060b070406000e60b0d5f0406006770b0704060060b0704001c3460b4d0706002860b07040600616df0b0704060060b0d2d0406006003d041906005
  | 6, 0, 5 => 0xb0704062c2960b040646003460b07270406296001607040600500470704460054c0b0704001c60b072d06002860b072dde060060b07041906296160704e0060063d077604060060b07c804001c60b59070406296001b07060028500110d0406005000b0406000e5
  | 6, 0, 6 => 0x4060034335e10b070406006113d0704060060b042f06003460b0704064e00607042f0630006000b2a04060050b072d042c00607040600343360b07510406006003d0706002850b070406001c60b07063000286000b0419062950bac0704001c6072d042f06006
  | 6, 0, 7 => 0x59700704060060b07040600546000b0706292850bde6a04060060b04062c00346d13d07040600607e2042f0600600490419060050b0704001c2860b07de04001c64c07040600336473d0704060060b590406003460007040600085000b3e0406005aa16070406006
  | 6, 0, 8 => 0xb4d0406300060b0704e0001c64c0b0419060060b07040600c760b260706002860b070406010060b3c0704060060b0706e5002863d4d07040600677160704060060007042f06295cc0b0704060060be40704060060b0d0406003460b0704e3060060020070406005
  | 6, 0, 9 => 0x78b042f060060b077a0406006000b0409060053d072d04060060b07060028346000b6a04060054c0b0d0406006070406002833607de0406003360b07040906006000b2606002850b0704e606006470b070406296160b0704001c6000b3c0406005000b0704001c5
  | 6, 0, 10 => 0xb078104060060704e006003360b041906002860bde041906006160704064e0060b0704e70600600042f06003450b5a0704060060b4d0704062963d0b0406003460b0704a3060060b07040f060063d0704063000616070406001c6000b06002834507042f0600346
  | 6, 0, 11 => 0xb07040600a26000b4d04300050bae070406006000b0704010050b072d040629600076704060050b8f0704060060b59070406006470b0406003460b0d040600286000b810406005000b5919060054c07042f06006160704060033600070406003354c0b070600286
  | 6, 0, 12 => 0x160704001c507de042f06006160b0d04060060b07de060028607040600330860b072d04300060b4d0406003460b070406c4006160b041906006000b0419060050b0704063029616070406005463d07047c060060b0419e00600600070406005450b0704062c006
  | 6, 0, 13 => 0xb0706002850007040f060050b070406500060b07e00600286000b04060017516070406460063d07040600346000b0406450050b2d040600346000b076c060050b070406009163d070406008661b0b0704060060b070406001760b07040600e8607042f0600286
  | 6, 0, 14 => 0xcc0b0704001c60b070406293461659070406006470b070406006070406001c3364c3d0704060061607042f06006110b0704060060007042f060050b070600289c60b3a07040600607042fe0060060b0704001c336160b0706002861607040f06006003d040600345
  | 6, 0, 15 => 0x3d070406002864c0b0704062960b510419060060b041906001c60b0704001ccb60b4d0704060060016270406005160d07040600600160419060050b07040600e960b0704001cc76000b040629345160704062c0060b04060034126d10b0704060061b07040600286
  | 6, 1, 0 => 0x160706002850b0d040600336490b0704060060b07042f001c60b072d04066f60b072d04060060b041906003360b072d062c0060b0d0406001c6001b0704060050b070446001c6160b4d04060060bc60704060060b07040600dc600160d04060050b59072d06006
  | 6, 1, 1 => 0x470b0704064360b072704001c60b070419001c607042f06001c63d070406cd0064c0b040600346000b0406004450b590704001c60b070406004f60b0704062928611160704060060b0706001c2860011070406005163d070406006003a070406005000704001c335
  | 6, 1, 2 => 0xb072d2c0050b04190646006160b070406296000b0d04001c50b07060028a060b07047c060060b2604060028600040600341250b0d0406010060b0d0704001c60b07e20406006000b0419001c5a83d0704060060b0706002833616470704060060b07042c001c6
  | 6, 1, 3 => 0xb042f19060060704062c0033600164d0406005470b3e04060060b0d0406460060b26070406006070419060033607de3704060060b070432060060b040600283460bde0406003460b070406e50065907040600336164d0704060060b072d04e00060b0d040906006
  | 6, 1, 4 => 0x490704060050007042f001c50b590419060060b0d042f060063d0b0704001c616072d04060060b5a0d04060060b078b0406006000b07001c2850d070406003360b070450001c60b04060034d36000b26040600500041906003350b070406008660b81041906006
  | 6, 1, 5 => 0xb0d04010053d070406001c6470b0704001c60b0704001c5260b8f0d04060060b07c804060060b590d04060060b0419062c0060b2d2a0406006160b04060034600073704060050b070646002860b0d070401006000b0406003450b04e00600346000d040600335
  | 6, 1, 6 => 0xb077a0600500070406780053d07040600336980b07040600600070600283350bac0704060060b072f06002860b070406003560b070406003b60b0d04062c0060b0d27040600600700704060054c0b07040600600070406006b50b0d0419060060b07a30600286
  | 6, 1, 7 => 0xb070406291c607042f190600647070406003360b07048a060060b07062c002860b0d0406001760b07060028a260b072706002860b076c04060065907042f0600600160704062950b071906002860007047c0600500070406001250b590706002860b4d0704001c6
  | 6, 1, 8 => 0xb070406002860b0d0706002860b07048d06006000b1906002854c0b4b0406006
  | 7, 0, 0 => 0xb0d070406006000b0419060050b0704062c0060b072704060060b070419060060b5907040600600070406003350b07042f060060b07040646006000b0704001c50b070406003360b070406001c60016070406005160b070406006000b0704060050b0704e006006
  | 7, 0, 1 => 0xb070406002860b07de04060064c0b070406006000b0406003450b07040600346000b070406295003d0704060050b070406300060b072d04060060b4d070406006470b0704060060007042f060053d0b070406006000b070600285000b0d0406005
  | 8, 0, 0 => 0xb070406005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fd038938d8183181b0e30e0e3ce383003040e00e10060c606
  | 0, 1 => 0xc38c3800e00a0fc3fd1bf0001ffff0280870838c00c100003040
  | 0, 2 => 0x3c02e7ffffe01c31c186fc6a6de3df1c0fc0a0fffff9b8f38f9
  | 0, 3 => 0xc383efff0ff5f1c31c1876c727fff3eff8f38f8c00c100003040
  | 0, 4 => 0xfc00003f1ff5fc07c17f890787183187c0f00a0e1be19ff03f5f
  | 0, 5 => 0xc3802838e38e0e3ce3e30830c0c38c383803840e7ce7e4f1cf1f
  | 0, 6 => 0xdbb02830830c00003c7c0fc0bf000fd7f0830c0244e567803840
  | 0, 7 => 0xfe4ff03f03840fff1a9bf93fc01c31c1ffe3fe0ffbff9bffffff
  | 0, 8 => 0xfffe3e38900801bf1afcffcfbf1830003fff8e0fffc383813858
  | 0, 9 => 0x3df3cff8938c0fe4ff63fff0e0fc0c10060c707fffc3838838c0
  | 0, 10 => 0xe64e7640fc0a6ffb1a9800001fe3cc380700700e24e36076c727
  | 0, 11 => 0xfc3000001c01ffc0d903ffcfbf0380283f9ffdeff8ff83ffc8b8
  | 0, 12 => 0xe3c0283f1ff5f183d91bf0f840fffdb9b8938c0007007c70cf1f
  | 0, 13 => 0x60c6000003c7f8f30e03c7fd7f603640dc0dd030e30e0
  | 0, 14 => 0xfffff83f00600e38e3807fc7bfe3c0280000000c00c103fe00a0
  | 0, 15 => 0xfc0fd678930c0fc0fd7f0e00a0fc3fd1f8e38e0fff02fc60ff5f
  | 1, 0 => 0xfc0fd00003959c00fd7ff03e40fc7fd7c003040d83d91bffc9b9
  | 1, 1 => 0xffbff9bfeffe0da3db1b6ef6e6dbb1a9b0830c0fc4fd67f83fc0
  | 1, 2 => 0xfc7fd036ef6e003f02838f38f8ffffb9b8e00a001b009ff13f58
  | 1, 3 => 0xe24c300f7cf3fe7ce3e0f00f00fc0fd1c000019ffb0283fff8e0
  | 1, 4 => 0xffcff8006c03fc20c3038f38e0fe7ff7c8108180380280f1c000
  | 1, 5 => 0x1c7ff0c6061c31c1ff6ff67fff1e9ffffff803f02e3fff6e6
  | 1, 6 => 0xfe73e7c0e00a0000fd037ec0a0fc3c100f1ff5fe00e100000707
  | 1, 7 => 0x3b029b8f38e0e00e103f0f646fe7ff1bf0fe46ff8ff80003646
  | 1, 8 => 0x180083f938d83ff3eff8838c0e24c30071c71ffff1e83003040
  | 1, 9 => 0x3c02e066c626e240203ffc7a71db0083e0fe46fff3e837ef7e7
  | 1, 10 => 0xe00c1006ec6a63c73c7fefc6a60240263fe06a0ffffbf8003858
  | 1, 11 => 0xfffc3836ef6e6000fd00003858fbffbfbff3ff827c26e4000000
  | 1, 12 => 0xfa71a1be0fe463c73c7ffe30e0c38c3838f38f8fffe3e3e9fede
  | 1, 13 => 0x580484910919
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0fc02a96adabafbbff5eb5f5aa5a82b5eb5f5aa5a82aebee0e
  | 0, 1 => 0xd7ad4000a80f5ffffc3bf400fffff0001f7df2fd7ad4100035f5
  | 0, 2 => 0x3c7ffff0055a5412ebee0e82083400bc000ffffc3aa96afb
  | 0, 3 => 0xd7a282bffffffffffc39569525fff282aabeaffd50d4024ab5f5
  | 0, 4 => 0xfd00003f57f0ad55d42aa95525bafbbfc000000a8aa897f43fff
  | 0, 5 => 0xd7a0003ffffffffffffe0820d0d7ad413f43f0045047c4a14a0a
  | 0, 6 => 0xfff0002a96ada00028280bc0ff000ffff5c35d000047c6a02a00
  | 0, 7 => 0xff5fc2bf42a00fffb83bfd7f000000003febf00ffffc3bffff0a
  | 0, 8 => 0xfffab6aa94000bafbbfcabcaffbafa82bffea0afffd412a16a0a
  | 0, 9 => 0x7df7cbea96a00ff5ff6bfff5f5fd0d402ebff2ffffd402a96ada
  | 0, 10 => 0xaa5ab680bc00efffb8380000ffffffffd541500ff5ff6bffff2f
  | 0, 11 => 0xfff00000140fffd0fc03ffee0e02a0003ffffdeffaffd7ffca0a
  | 0, 12 => 0xfff0002a16a0abafffffffea0affffc3aa96a0a0050028000a0a
  | 0, 13 => 0xbafb83aebee0a0002bfffff5f5285fffff43f00d50d4035ea000
  | 0, 14 => 0xfffffd7f42e00ffaa8015695f5fffb83aebea0aaa5a82bfe8000
  | 0, 15 => 0xfd0ffc6a96adafd0fc2b5ea404fd0fc03febff5fff002aebffff
  | 1, 0 => 0xfd0ffd40011f1d50fffff42e00ffffc380011f1ffffc3bffc000
  | 1, 1 => 0xfffffffffff00bafbb7bffff0efffb83a4aa4d4fd0fc03fc3fd0
  | 1, 2 => 0xfd5fc03ffff0002f03d51411f1fffb83bfe800000a0097f57f0a
  | 1, 3 => 0xaa583415695254500340a00a00fd0fc940000f1fff0003ffea00
  | 1, 4 => 0xffffc000280ffd70d403ffff00aa5ab68a14a0a92a93d4a14000
  | 1, 5 => 0x57ffffee0ebafb83bf6bf25fff0003ffffda02f036bffffff
  | 1, 6 => 0xaa528280000f1000ffd75e8000fffd410a15bfbfd0a800001525
  | 1, 7 => 0x2f03fffffff5ffffc3bffff0effffc3bffee0effafc10003fff
  | 1, 8 => 0x55a5497fd6ada2852beea82ad0ff5d40001400afff54035435f5
  | 1, 9 => 0x2f03fd569525aa5a82bffd52555a0003ffff0efff28035eb5f5
  | 1, 10 => 0xfd0d402ebeeff2852bffffee0e025036bfeae04fffbb78003fff
  | 1, 11 => 0xfff8343ffffff000fc00002adafffffffffffff00003c40000f5
  | 1, 12 => 0xbafb83aebee0ebafb83bfeb5f5d7a8343ffeadaffffffeebeede
  | 1, 13 => 0x4504484000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 234 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 234 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 234 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 234 then wireAt i else 0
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
  | 5 => 308
  | 6 => 202
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3bb7b05a3b4174e73aa2e276397ab13e39760cc439209e7238da78c038c9eb163858689d37bc70d8372a7c5d369e1a453558980c339d14da33983e4b327ba01b308138b12f4793972c298d462c0b851c2bc458522b6976ac2a1210ca29f1204a2977d6c926a629f1253c66e62520032624442d32243f56a323b3d14121c98ad121013bc42061a4832021932f1fc687291f7a6e6d1e03d84a1c2b91e019da406219cf6904192361bb16211b5915c7fb3813caec621222b4531145c8b110c8ab870f63a6900f350b180f0260ba0ed2da210e8c41b80dffc8340dd93be80d8a90a80ba204d10910a65208f8d77208b4e6c406c178d604debd0d038767820267331a
  | 5, 1 => 0x6ecbae436e5a87dc6d260c6d6d2135de6c34ad646a6dd26769de4c4a67a650ef670125ba6525170164f39de3642394a463fb1a5563c3714f6312923e623e14e260c3122b60b99c0560855670603def695ff288a35ed288e25cdbcc015cd6dbfb59b93f2a59b7eb2959b7ba6c590cac695870f53355c1b3dc54abd7a9547dac55546ba53e53617b6d5314be43527be1a75269573251cc3901518fca97517fd18650a8cb804fa1ad914eaa24df4e1e64214e198d924cf15c5a4c7765ce4c1250dc4ba2e2664ba1a2d749a5ccad463993924639272545ff56eb434df4674332177640c04dbc400634443e191f7b3e10334d3d68bb9d3cee81e53cebe3cb3c402923
  | 5, 2 => 0xa44c107ba32aaafca31741f0a3126b61a1366c63a12243139ce29a989a2b0a0c99d41165977ea90b967b719a95a228209545ce88948803ac94749ed392949db791fffc539107b4e18ffb40398ff669aa8f5122198ee0809b8df49cd18c8674768c7577068bdf46858b6cd0ed8a5d6e768928a02e883ef1be874a7c39869e665784e5d0f2842a729e832e7e5a82cd38848069ad3d80115c127f2cada57f24ddea7c7fbe8e7c729c917a8c50a0795292f67898eaab7869e4ba784708ee7731055c76ae9709764a20d57625c62174bf188e73fdf4ca737de4b37359f120734b89fc731c58f7730a8292728c7121716c746f709749946f8ffeff6f780a8e6eecf485
  | 5, 3 => 0xd7884a8ed6440ce0d5e64593d0fd6e99cfbe7504cf7e460ecf7a8456ccc82d7acc833fdfcbdfaa51cbc8bb1acb9ab7c8cb538bb8ca1bd3b5c9916235c98c8ba6c930cc18c91e41a3c7790d20c73d5e2ac55f78f0c55aa261c549f835c4e9d50ec3e5d254c24164b4c1458dd3c0ccab5ac0875342beb0c851bca02984bc930a5fbc68e0c8bc079af2bbf5107dbb050500b937cce5b829d31bb7dd73d4b73e619fb71edff1b64d8f0cb6097297b5a6d0e1b519c647b45c3508b4575e79b1e3f745b0c9d09db0153d82af799cfcae877c75add24f68aca5508aab8748a2aafa2ab6aaf55427aa41c543a828d88ca81c3242a7c01673a668c7f6a64ab497a576a76f
  | 5, 4 => 0xfe9504cffe827a5afd4cf349fd2f9ab0fca352edfa0df30bf9968d0af9565e14f840a0b2f7fe06ddf73f4caff6e1d746f6a2fa9df68ade7ef5a25667f4f89bd1f4a8dc1cf3db7925f2fc5bfef2f7856ff19bfe59f0fd1e05efef908cefd2a1c3ef90201fecb908c5eba8940eeb76522feb1da5d9ea796ed3ea5ff299e9f3bc1de9ec5887e9e131a8e7e3c378e778ff23e62e0954e5ece2a2e5677fa0e4fac21be4c1ab10e3f08d34e31a49c9e300b188e296860de25cbc51e23171bae0ff092fdd8672e9dd6795e1dc064ea6db6b8db4
  | 6, 0 => 0x48d48d6a46fc9e734638bc0345de45e04446364143cbfcf34370c8e1434df46743491dd842ab7d4b42a77a9b42a2a40c416e5c283e7591563e70bac73dffed743dee5dfb3de9876c3cfbeaba3aa69dd837bc70d836af15f834c5507730d9886e305ed37a302ee497302a0e082fd272bc2da41d8f2b11d46e2a827dde2a72dc5029dfe90329d448a429cf72152956333e293946c128a459e924bd8a78249d610822e0944b213b33881c69f4651c2d5a561c2883c719c45e54170178b31390a397128d66fb12161f0e1036f8d60fed498e0fb6f6d10f63a6900f0260ba0e310d2b0d6ebd470bbb6049097343b50911589f090c8210073f807c070ab5370620e99a
  | 6, 1 => 0x9374a8b292cc13e3925c6e2e9257979f912c7f73907948c58feb42498f97c61e8da572488a37d7698a001e7389a9dbc0895ee1208902944a8715e09a86ef544e8471b48a82cd388481729c49813995117f95e64c7eb9f2877d6da2187c8380467c70f5d178f12a1a7738fc967713062575b96b5373f2fc8a7361c2ea72deca3472aca5706daaec266da414f96cb2dc486969470569647076641c84cb638b81de63760aff5fa23d215f90f1ee5f5742815f4421ba5ebcee5f5d6d0d235d0e41fb5d06a59a5b25c004541ee3ac53f08e0653de039150fd74fb4ee98b7b4d0b67864c2c264e4c0bcfb04aa2d9084a42172549ce25c8495a244b494e4b354926cdbd
  | 6, 2 => 0xec490353e9ceeface9732949e66165f1e63c24d3e6374e44e50c3618e3a77b58e06867a9df9b2bafdd329d31daf47542da90f8f0d929f383d8ba77a3d88f1b14d7735298d6572792d2dbdfc6d0b1d339cf7e460ecdf7ec3ecdef792acdeaa29bcc7c29d1cb4886e5ca0f6ac1c723a973c60bfdbac5dd817cc5700b44c4261685c354cf67c2e35fefbf8fd7bebd59f062bc640ccdbc5f363ebc079af2bbe5f767bb341e12bb2aee5aba73f77fb8ac1506b796d4bdb71cf63cb6be870cb5238496b3e83135b381f3c6b32afe92b1857134b15ffd1fb13c38cab0895a51ac192ca2a4a5e337a3ff4a9ca3954a7ca2c94220a1d413bfa0eb1e2b9d44e6819c1bdd46
  | 6, 3 => 0xff3497e8ff13f26afd74b38afd61eb87fc4496c0fab971d8f71a1797f0dc2aa3f0d1372bef6113a7
  | 7, 0 => 0xdd329d31bc640ccdbc5f363e89a9dbc043cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x401000e1000a1000000280100841000000002100c41000610000001c9100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x65698148150801865558887603543210
  | 5, 1 => 0x31995181a5781660ba51886868486678
  | 5, 2 => 0x685991285839991a1888865138280671
  | 5, 3 => 0x1200138a811586852664838161311358
  | 5, 4 => 0x485558084838ab38711188a168318819
  | 5, 5 => 0xb8aa87883742138a9544180891188881
  | 5, 6 => 0x5556888638515aa24139805770888389
  | 5, 7 => 0xb888554b82788133448322a5a9816011
  | 5, 8 => 0x1b5881118736861423685511a188bb0b
  | 5, 9 => 0x22115b00288538881a00
  | 6, 0 => 0x46681815858aa9858813255552844501
  | 6, 1 => 0x551b85155833122555a8555555558185
  | 6, 2 => 0x8015551395825185855558811685951
  | 6, 3 => 0x55998481558581878545155558185855
  | 6, 4 => 0x1151555881515368a095168585a88818
  | 6, 5 => 0x51a80081185185155458515511388251
  | 6, 6 => 0x1555586551
  | 7, 0 => 0x55555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_576 : ∀ i, 576 ≤ i → i < 579 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 576 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 579 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 (range_split z5_480 z5_496))) (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 389 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 389 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_60

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 24, 26)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 9), (2, 3), (2, 6), (2, 10), (5, 4), (20, 4), (36, 4), (5, 7), (22, 6), (38, 6), (40, 8), (13, 9), (26, 10), (42, 10), (13, 12), (28, 12), (44, 12), (13, 15), (30, 14), (46, 14), (16, 24), (17, 19), (17, 25), (18, 19), (21, 23), (22, 23), (26, 24), (28, 24), (29, 25), (26, 27), (29, 31), (30, 31), (33, 35), (33, 41), (34, 35), (37, 39), (38, 39), (40, 41), (40, 56), (45, 41), (42, 43), (45, 47), (46, 47), (48, 56), (49, 51), (49, 57), (50, 51), (53, 55), (54, 55), (58, 56), (60, 56), (61, 57), (58, 59), (61, 63), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 5, 20, 36, 5, 22, 38, 40, 13, 26, 42, 13, 28, 44, 13, 30, 46, 16, 17, 17, 18, 21, 22, 26, 28, 29, 26, 29, 30, 33, 33, 34, 37, 38, 40, 40, 45, 42, 45, 46, 48, 49, 49, 50, 53, 54, 58, 60, 61, 58, 61, 62]
def r2sG : List Nat := [4, 8, 3, 9, 3, 6, 10, 4, 4, 4, 7, 6, 6, 8, 9, 10, 10, 12, 12, 12, 15, 14, 14, 24, 19, 25, 19, 23, 23, 24, 24, 25, 27, 31, 31, 35, 41, 35, 39, 39, 41, 56, 41, 43, 47, 47, 56, 51, 57, 51, 55, 55, 56, 56, 57, 59, 63, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 16
  | 6 => 76
  | 7 => 116
  | 8 => 64
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb942782e6948e97ddd28a9ec613d3fac59e197ea73b666ca27851138eb4f0cd75f297b26c5575ee272190f721dcb49920b4645c1ab56b5402f2c778018729fd
  | 6, 0 => 0xcdf0f175cdcdeaf4c562766dbd5b5e23bc4c1ab8b9312e6eb7bef3c8b5286449b2e95f22b12da9dab02f5491afe39693ab9acc3ea9cf09e4a3f8d2b89f0e15a699b8cdae96c080f9950c626994916d8e942e69449410f19492ddc5cc8c0d6d0087e85fb47ed895de764faa81737bfd786f3e5c3c6f2772f96f0e2c6a6f01961567d0eb4d66c4cfd9646f3b9162c822da622fb0865eb053aa4ef3e6f04d5cf1e04cfb60fe4b058b68429d2d7d41ae5f6141ab194d416af65d4147efdc3db0c07e358f01c632e7554d3296b0182f84be3a2f39c41a29a852812848d70a283cb5062819ae8527db24241ab56b5412881a8e11855bf10a1987400616694e0044fb91
  | 6, 1 => 0xfc05b8baf34a227ff140691aeb17dabfe27b9afdd9e2ecf8d8099bfcd54f916bd503d36dd22a5892d0ed351fd07c86d3
  | 7, 0 => 0x8e46ca478ca1dd548a31a9ec860c2be68394a9d481e87e9381c57812811d3afb7c14ddb8791b07b577d27db9759208f2727e079d7162bd456dbfc02b6722c01360e9aef25f4dc09b565e118d55ef4f2353a4276353a0e14f533d603a4fad19824f5a6fd74ec7e2194d5cf1e04cacc4fc4c1ac3744bd7c0734b59e911478a6e5d42e48510416af65d4147efdc3bc972183b422d213a8e31643820348c37b77bff3798cfaf359c705f338eb6852e1d7b042cab33562c73341a2b8b31f1292d555f29183f4926fa869a254c936024831ff6237b23f3226fc5be1e3667071d490ecc1c70b31c183ffe5a154ef3780a9cd3050868b13b078af67c05a102cd019ba605
  | 7, 1 => 0xff0402b5fc051c74fbe215f3fbbcb1d0f98630cef8c0b716f38d6f6cf3112e4ff0ded38dee2ae944ed8e5ccaebc05f85eaa60f99e34e74c9e3487461e33d926de27b9afde2724ed5e08ef68edfe6b977dfc3b2f6df4ac80fd7e334e3d7c02e62d7b3164ad1c60fa3ceef46beced1b316c85246a6c71e2c4bc68314e4c47ed87dc2251c93c07565e6bac311dfb5627960b3c5e788b1022d5cae53917dadc6d4e6a6238404a4c5f9729c9244319b55290c9a3188819a0e820097fd24de94e3ca5f9400e2b09350940a8ef4719a8e630283
  | 8, 0 => 0xff123350f87f3071ece046c1ec01c0ebe9877a69dc06615ad982c8fbd2c7c583cad7f953c9d81675c82a4e78c638f60bc2d474bfc2157f87c026c9e4bf51c55bbe620e8cbb5f66ffb14a7c74ae08364ca9167547a708bb6da4c9dd9798c698489076132388c8f860861b4d85861a5c81836cb1a6801c3ae37d57e2b57a98c0657a076bf279e8d72b773a3b4c7515aaed6f36b6b86e04382c694eed63668b33376608c4135f3a646d53ebb6ee5360be5f533db7de4a6cd03a47e5621743cfd02242694ba6408d44063bcc4b8e35db2393352b3a59327c9e7a273fec7024c4815c249150912140d9ce1d3ebfa8196939d2085dcf4705af336801dd076b01c0cf2f
  | 9, 0 => 0xf61649e1ee12c54deab44034dcc8f24bbde6d522b749d50ab40748eeb158ad0f5d017f513e51fe3b3ba45360358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffaaaaffffaaaaffffaaaaaaaaffffaaaaaaaaff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccddddccccddddaaaaaaaaaaaaaaaa0000000000005555
  | 0, 1 => 0xff00ff00aa55aa55f0f0f5f0f0f0f5f0ff00aa55ff00aa55ccccddddcccc8888ffffffff0000000000ff55aa00ff55aacccccccccccccccc00ff00ff00ff00ff
  | 0, 2 => 0xf0fff0fff0faf0faffffffff00005555ccccccccccccddddaaaaaaaaaaaaffffccccddccccccddcc55550000555555550000555500005555ffff0000ffff0000
  | 0, 3 => 0xffffffffffffffaaff00ff00ff00aa00ccccccccccddccddff00aa00ff00aa00ffffffff00ff00aa00ff55ff00ff55ff0000555500000000ffffffffaaaaaaaa
  | 0, 4 => 0xaaaaaaaaffaaffaa0000000055555555ffffaaffffffaaffffffaaaaff00aa00ff00ff55ff00ff550000550000005500ff00ff00aa00aa000000000000550055
  | 0, 5 => 0xffffffffff00aa00ccddccddccddccddffffffffaaffaaffffffffff00ff00ff00ff00ff00aa00aaf0fff0faf0fff0faffffffaaffffffaa00000000ffffffff
  | 0, 6 => 0x5500000055ffffffffff00ff00aaaaffaaaaaaffaa00ff00aa00ff00aaccccccddccccccdd0000000000ff55ffccccdddd00000000ffff00ffffff00aa
  | 0, 7 => 0xffaaffaaffaaffaa00000000003300330055005500550055000000005500550000ff00ff00cc00ccffffffffffaaffaa5555555555555555ff00ff5500000000
  | 0, 8 => 0xffffffff00550055ccffccffccffccff003300330033003333333333333333330000000000ff00ffffffffffffccffcc0000000033333333aaffaaffaaffaaff
  | 0, 9 => 0xff00ff00cc00cc00ffffffffccccccccffccffccffccffccffffffff00330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x62428822a182032a51420304148a87080c9815080c49222a1c1820221420318048a901e0c48150e1070902a2c6831205420304300a8b062408a50c0c48510a1c2030405430406082a8406080805
  | 6, 0, 0 => 0x168c1890289882106240a063e18f0312058c10080ce8160c10182026583040624291616182032a0582031204880608701890201818902208996001c20304054d86080c48160e1018902698203040489963040b8902218b0b080c1016
  | 6, 0, 1 => 0x20101ae02a1969006240ab60c10189280185841c240916584018902ad8586542408860e1018902898304062408060c0c4811065949c06240a8620101894e9983a5062408860e9020312058384062409160e10e0312058f87380c4816
  | 6, 0, 2 => 0x1618203660585a9062409a63e2ce031205830406240b26001820312154583040441161640b890221820304048a86161820e1205820304c409163040203129d838b080c101630c0189022183a9380c481600101890a45578606240886
  | 6, 0, 3 => 0xe0c4811045839c062408866c18f03120597840624091616402033a058586060808860c10195020183a5080c481616101930245830406080a860e10182024585840625a916169418902d1818902208a860c1018262058d8606240886
  | 6, 0, 4 => 0x16c018902219c0406240916167018902dd97a9380c48165e182031205830312044006161820326058386080c1016161820312d5858608a848160e182032a0583b6380c4816
  | 7, 0, 0 => 0x5a608031204439616101890245c00b062408822c616100624088716182031204d3806c4108312058f870c1018902e0020312048a8600e882106240b0b0c1018902d1db0b200c4b910e4020312e44287161918406240b8016101820245960b0c0c48110e6080312044267
  | 7, 0, 1 => 0x201018902f543800e1018902458007087018902c2c20312048a275e2c30406240bba16401890221c590080d7017ae6080406240a070e1821e06240b80200c481109985a90c0c48110e2c21c06240917002c30406080b18201018902f1d486080c48150e2c803120443b7
  | 7, 0, 2 => 0x1618203120513c216401890221c590062408882e182031204899716943031204438b0c902031205c590080c4c07ae1d486080c48170040189722143070c101890201c006080c48100c41f83120442872c2c30406240b8716181890221c590080c4817ce2c803120442b7
  | 7, 0, 3 => 0x6c2c803031043982010189030dc304062408850eb05900625c88720101818821438b52101890245c5a9087018902e2d486380c48176c2c80312062bac16182031205d786087018902e7c586080c4817582c80406062390080c4818aa1c586080c48186e2c80406062437
  | 7, 0, 4 => 0x6c60803120443876c182031205c386080c48110ee8c100624088716182031204038b0c0c48110d1d698201018902e00203120489960e2c20312048b871610e031205cc2c201018902ed8586062408878e2c80406240b8b20101c60315c586087818902e2c80312044267
  | 7, 0, 5 => 0x1618e031204438b2124189030dc304062409150e1821c06240a87744022106240b8b0c1018902ddc006062408850d20590080c481700401818821430b4a182031205c00b527018902c2c80406240a07161820304048b800c1018902658c10062408856e2c83f080d7017
  | 7, 0, 6 => 0x582c8040625cb90080c4814cf1db10080c4814ce003860624088620101890221338b2010189730ddd10080c4814ce6082106240887582c84906240b8016402035c0585a3080c48122ed85840624091700bc30406240b361618e031205c584062408822e2c30312044117
  | 7, 0, 7 => 0x582c803031043870c101890245c386087018902e4248312044287
  | 8, 0, 0 => 0x30406240a8600d8590062408870000804060622860040203120442876c2c849080c481816424840624088800d8c10080c481700b0590080c481700608040624088700e8c10080c481784d8590080c4818002c80406240c3700d8586080c4817002c30406240887002c80406240a6700d8590080c0c47
  | 8, 0, 1 => 0x7460590080c481800d8590920c4817002c84906240887006080406240a67004248406240a87164248406240c580000c10062408860000386080c4816002c803130008870060804420c4817842c849080c4818002c30406240917002c304380c4817000058606240886002c8038c240887000059006062086
  | 8, 0, 2 => 0x2c80406240bd7002c8040718481700b05900624088700e8590080c4817000080406240a66002d486080c4817942c804062408880000584062409161641f8406240bd800d8590080c4b976c2c83f080c4818002c8040625c8871641f8406240888742c83f080c4818302c80406240888000080312044286
  | 8, 0, 3 => 0x2c8040606208774d8590080c4818002c80406240c57002c804420c4817012859006240887002c804960c4817002c804062600170108590080c481700005900625c886002c80406240c17002c83f062408878528590080c481800008040625ca860060590062408870041f8406240a87001c586080c4817
  | 9, 0, 0 => 0x2c80312044300201018902a18590921018902e00c10080c4816002c30406240b00164020303119b0b201018902e2c80406240887942c80406240b80164020312e585907e1018902e60590080c4817
  | 10, 0, 0 => 0x590080c4816
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffe33ffd45fffb6cd8c516ffea2d6dda33f03f07e07fe000db0d31b61f97e029a2ba53469ba73516516a2c49123000000000000073
  | 0, 1 => 0xfc0fc0a536da5cf6c3fc6d87f7f80fc0529f80db49ce9a2ba53469ba00fffffe00124c8000feb581fc92d8ca68a294d18661c00fc0f81f801fff
  | 0, 2 => 0xdbfd3fb6df97e33fffff800493273a68a294d18661cd45945a8b1244ffa68ae94d1a6e1c2ba400574a48973000ae800124c9cfffc007ffa48900
  | 0, 3 => 0xffffffffffffe33f03f07e07fe000a68a294d38665cff01407e036c000fffffe07f24fe300febf81fc93fff000ae800124c803fffffa8b5b768c
  | 0, 4 => 0x516517facdb123000000574a48973fff53fffedb7fffffd45fe036c000fc0fe9f81ffc9cc002b0000492000fc0fc0a016d800000000014800973
  | 0, 5 => 0xfffffff81ffc8029a68a534e19b73fffffea7f6dfffffffff81fc93fff03f03e02c005a336ff4dedffe5f8cffffd7fffffb630000007ffb6cdff
  | 0, 6 => 0x280000049cfffffffe07ff200516fd6a2d6d92300fc0581f800d8ca68a294d18669cc0000001f800dffa68ae800124c803ffc0ffffa49f8c
  | 0, 7 => 0xfd6fd7fadff92300000000b80058f029028052006dcc0000056024800003f03e0500069c3ffffffeb7ff68cae9ae95d3b6edcff03fa000493200
  | 0, 8 => 0xfffffe05324edce9fe8fd3fe19fff01701602e001e3d65d75acb9e678f00000007e0037fffffffff47ffa70000000b2e59163d4fd4fa9f925fff
  | 0, 9 => 0xfc0fc1481a68003fffffd3469ba70fe8fe9fd1ffe1c3fffff80bc9378f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffe411073ffffffff90441cf3ef7fe7c411073f17f17e2ffe04ac30c31861f87e878eb8ef1d7fbff7f3ef7fe7c411070000000006fbbe3
  | 0, 1 => 0xfc5fc5e08416ea70c30c6187fbfe3fc5fc5f8a416ea78eb8ef1d100414fffffe0000000000e80e81d6fa456e3ae3bc75c671d00e80e81d001fb5
  | 0, 2 => 0xc3ac3b875f87ed7fffff8006fbbe3e3ae3bc75feffdfcfbdff9f7fffffe3ae3bc75fef1d830420060efbbe3000000001beef8fffc207ff800000
  | 0, 3 => 0xfffffffffff917bf17f17e2904008e3ae3bc75c67fd7f17f17e2904008fffffe0740010500e80e81d6fbff7000000000000003ffffff9f10441c
  | 0, 4 => 0xf3ef7ffffff917800000060efbbe3ffffffffe417ef7ffffffe2904008fc5fc5f8bffefac000000006fa042fc5fc5e0841002000000000001ba1
  | 0, 5 => 0xfffffff8a4100238eb8ef1d719ff5ffffffe7c417ef7fffff81d001fb503a03a0740010530eb0ee1d7e1fb5fffffffffff9178000007ffffffff
  | 0, 6 => 0x6e87ffffffe2ffe04af3ef7fe7dff91780e80e81d000414e3ae3bc75c67fd40000001d6fbff7e3ae3a000000003ffc2efff800414
  | 0, 7 => 0xfffffffffff917800000000000381000000000006e8400000060efa04203a03a0740070d3ffffffffffe45e0c1080183beef8ff17f1000000000
  | 0, 8 => 0xfffffe000006e878eb8ef1d719ff5000000000000e04714710e28e638b000000074007ed7fffffffffffc7e00000038a398e2fcfbdff9f105fbd
  | 0, 9 => 0xfc5fc5c01c60103ffffff1d719c74ffffffffffff1fbfffff800000381
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 76 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 76 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 76 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 21
  | 6 => 251
  | 7 => 1240
  | 8 => 559
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfed8a11af2590831ef771ac6eabe5658e72788cfe1e7ef85d9b86440d46ad7ecc7988dedc2074bf5bcc7b2ab942e6944855fa32a7c328caf6f0e2c6a6dae8adf57124fd51a994c491779450b0e69580f08b887c7
  | 6, 0 => 0x3f25fd303bcc4b8e3a7538ed39bbb86639997e9438c088fd387b52bb37f6baf537a4fb22379a7acf364794543574ba8832fc7e7c32131b5c312d4cba3035213e2cad23f82cab33562ca14f1b2c8f144b2c6a18bc2b1f9dbc29f9425f289210ce2792a3eb25d70bee25307455221ea152219391491ea004d31e773f061d2cefc11ca8ccff1c70b31c1c11740f198e9dca1960f40818f04f93186a5f59162ca5cf16099f4e1554fc13143c9b2513810b82136e85710efd143c0e2eec270cbde6cb0ca8ca970c73a9c10b8961a60b2e85660a5e1fd1078af67c076ed77107463008068523ec05ff60e205d18a9305bb55e40555dc9304a07c4901b05aa3016ce2c8
  | 6, 1 => 0x72352e527222d4ef7207580370c7397570bc95f370422e5770294bff7016d87e6fd46fe16f4bf27a6f4591c86e13b8366b8c3ce46b38001a6b02950d6ae32fde6a2a395d69904ec9694eed63691a935467486de6668b3337664a189d65f0242d65c676c465b33791631b80b262ce6574622a714261da81d35dbb66255ad1c1b55a841607581991455749b5335687184b5666ff3e523a228551a3b229518a5596509237e2500a22b14df8ac9f4d40d2d54d25d2d34a6cd03a4a2bb5a04a2554ee49f537ca49cdf0ab491065fc48e58c7a48284047463ede2543cfd02243c041ad42694ba64228310c417ae7e7414ed7524131b0e9412bd0d14129aa4940cab490
  | 6, 2 => 0xb810243bb80729b6b73d4a6fb72f51b6b227e630b092519eac152e33abf227b2abe757e4aafd3a1eaa54b8b8a9167547a8976f27a3b0f630a0bab3f3a093ea93a056116ba046a8359fe3d6d89eebfff09d13f6189b55290c9b44c4569b390a019b16782198c69848988536e297556b2c96053d6d95e0353d9552d85495371558946415e894410f67940f2e219315e26990583cf490036cb88ff6cb368fc8f4e78f247c9e8f01761d8d19fd948c78e2518c4a8d688b6a557789f2f6b88989ed48888a453687f346a287d1b6a287c57053871aeaf28355f6a07fa452e17f1c29d27d9d7ce87c473df57c328caf7ac399fe7a98c06576c64c17765c0a16730619a1
  | 6, 3 => 0xff7d737efc3bb189fa0e42d2f8ae80c6f88b7a45f7317530f2f50f44f20abe3ef132628eef9e9be5ef838c2cee4e4897ed23beabebf31a94eb3a4ea6e99cf2e7e90eaf4de79da9f1e6609feee5548826e2633c5be25f7bf2e1996e53df9f08ebdf0641ccdeddbc76de29ad41dd580b4fdd14a80cdc4ca5eedbc63c43d928c7afd5b44c55d5a4762ad4f91ed3d0a7cda7ced327b3cad7f953ca634f52c831d37ac7d2ddc1c666f5d9c6143641c5fd5e6bc4b5d224c492cba3c2d474bfc1406314c07565e6c05946dbc0344b4cbfb5eb9abe991674bb390de7ba04a7adb9e604f2b97141a7b95ecc65b8b65bc9
  | 7, 0 => 0xed51c0e0e6bfd880e58868a0e4719060e41de8b0de050250db6ae630d4b6ee40d0fc4000d0b4b9c0cfdf2310c1b94cd0bff3bca0bb355150b9db11b0b66943c0b0d46330ae4e73e0accc2510a5db90d0a3643350a08b6a30a01adfb097f4255093426e0092d9a5f0918ed4008ccdd3c08c04d1d088d0f52087d45640875c2bc0841b03c08026f1307b56b3406d1977a06a471e5068efc2406858b010672c3e80610f64e05b329cf05af33680593145d056af0ba0544cdf6050cdc22046f3483043d33b90404861503c1e6e303b1e82a03afd0810370d01e0342f9cf0335143e0331cac602d36254025ebca50229321f020a3495010155d7007e6b57002f67f0
  | 7, 1 => 0x1a69fe841a415eef1a07459319ed676819ea89b319bfab7f19ab1c6a1984a60c19729319196c97d41948027b193bf80a1927c559192329051915a6ab18f4e10a18b26e2218917f9417e17fa417bd685317919cb61763243a1747ce40172afb1816c4ecbb1674e95d166c05e016640b2d1656f99b163d5ab7162cb3dd15e3d4b915e149c415cd944a152d86e315290c8714dedea3147d503d13e81e5613c0ad1d13b639f413ac2e7a138eec7e132f6d15131fe96f12e4a74a12b894e5128628ed12777640124ae4e61229b7271205328f11b2f3431182c6e9115b2e17108dfb001082e40b0fcf05c80fb9c5eb0fb5ed580f7d0cdf0f5e8c8c0f4449ac0f42e022
  | 7, 2 => 0x26099ed525d65cfd25cc306725c5372925c0e50e25a2fee725a1eb182578e9862567d9b32565128124c4815c24915091241a19e723e9137a23e1233a2399309c22f4630822b12ef021f0ebfc21da66e821701c682140d9ce213b8299212bd5322118d8ca20b6d82820892a7820814bc4202d9691202b40b21fe54a321fcef5c61fa9b9161f2e7fac1ec8714f1e9a33da1e8ab49f1e56cbc31e2e9cce1e1b2e8b1df5c4f81de4ce581de210981dd645d51dcebda01dc8abd31daa88951d7f29a81d64beba1d64551f1d1a31a91cd136001cb356241ca711891c9385c61c92106b1c80d4d11c59b8491c54452b1c166f5f1c11740f1bf4b44a1b9b06e31af0de74
  | 7, 3 => 0x32c2068732ac8e81328aacd0328a68dd319ab20e3122624030db987a309c69a13086291c306461c7305ce7b3303247ff2ff39f242f953ec82f1333142f0d858f2eff80e52e980a812e3d16c72e1add622dd94f542dcd64312dca65fb2d7eac952d48cd4d2d0b08af2ceb468f2cc710002cbfb75d2c7be8862c60eef42b87e7692aff1c0f2ad101ba2aca669f2a71ab6e2a71985b2a5397342a3e98622a3a66b229fbfd3129bfe79b297400f82959a0af290c466228acf73c289037b82870857728641b18285080302841fab028226dd127ff675027d27a5a27b5d8e22794709c27872db927817c29273c4f3c271e4bdc26c8b5c626c840ca26b6092926144d36
  | 7, 4 => 0x3eb167ca3e51fe3b3e2a98cc3e209aba3e1d41303e109cd53dde00c23dccbcab3d9603653d82fb2c3d71fd593d4d45463d43831d3d10b9f73cc6eb813c992b2f3c7eb0e93c15c93d3c05e1c63bb4ec173babd8623ba453603b8ce1873b819cd43b62f1fa3b4ce2a93aca73853aaffb383a99cd023a5377493a03315539bb472c38fe2d8738de45a838db6def38b3f817389f37ce387cf5323805462e37f723b837bd292237b2cada3741db1b374100aa36d40a5d36817d7635db239335ccf2f8358f846f35895b04358231293532e67c350e8d4334c730bd348ee9a334824e4b346473883458ce5833fc13df33f8bf98338b1457332ff08232d4864e32c69f34
  | 7, 5 => 0x4b435eac4b3060ba4b2be88c4b2460544ae809a44a93fdf64a50b12f4a4cd7ba4a4cbebc4a07ce4749d837ae49d75a5f49d03e87494f1930492e513d4906e25f48bff033489f703e4887d501486b9cc547e56217473a6d924712418846b099304697f60b4638de1a4600690545bd00e645661be644c798e444ae4d9044637b7c4449f6dc44462f21442d00d1441fad5c43ff470e43f8662a43ec44e643d43bdf43c35a3743852168433fa33f429ca122424d2c9b4222f01b41eec1fc41ea936441c9bb0841ab955a41863cb0417c5d42417ae7e741588a444136cd1a40bd4a35405847443fe1dd833fd9664c3faa646c3f19f54a3efae0763ec4651c3ebf5c10
  | 7, 6 => 0x5b212d615a9cf1fb5a757c2359fd0b2459fc63bf5996f09f58ef4d3d58ec85ee58dd2e8f58a852f358a5bb285845bc75578a7e975789f01b574a3c075743c5bf5735f67a572aac1e56d3c25556ac946156abf8c156338dc4561755885604e29b55f8209255f262bd55ca84545593c9de553eb09b54d626f654b9eeba5431b23f540139a35368b9a95360be5f5349833c53449f5453272c7c532198d352996d675271f78f52504350520b52db51cd60d251936c0b50a7d0d150a4ce5f4ffb3acc4fbdb5a34fa77cfe4f968dac4f3f04dc4f09552f4eaa869d4e5a8cf94e1c7b884e10be834defa2b84def43ed4d0e53624cbb6c7d4ca2cc974c42aaa44bfbeabe
  | 7, 7 => 0x68badc8d688c5c7268832f496864628b685cc740680b4b5c67eba76467e36ec267a20d5c679b211f6742a7d366ae5133668c788066731261666f142c6608c41364c5cdee6493563e645d429a6438a62063ea40ce63df354763d45e7463b09b5e62d8cb5d62673e91623567bb620d34bc61c7627361936f60610788a56104bb21609dc3936088d7de6048fec56018ea43601407685fdec53c5fcef7565fae7b465fa384655f6d1f7c5f3a646d5ef7b5895e88f3ec5e7bfcba5e7afffb5e68b93c5e053f7f5de0c5d75db7a25f5d42352f5d1815015d16f7cf5d05a0265d017f515cf0c0825cc01deb5caba7035bdc9b3d5bdbb0b35b5957b45b56eed25b35fa0d
  | 7, 8 => 0x74f972b174c6b5f07439f9597425f87573e9c48973e5a4f873c1a1c173b1119373af0a6e739d6ef2732864177308071d72d87a3472c7a5f272ba3b11724ad6d271d3a02871cfa26f71afb5527112f25a71006e8f70e8ab9670e3dc6970cd5ae470cbec1270be61217084376f7067e71f70596b3e700f7e036fc2e2136fb5b6716f2eb18f6efa600f6edf7c9c6ed14cea6ecf3bf56e7696f56e09f0ed6df1abd96deaba066d8847ba6d1012796cea49aa6c873f416c6b07056c62595d6c5e9d666c55ce416c3e96666c30dafa6b6f4ef26b3c1e276b3af8516ada9cdf6ad963c86ab9dd9c6a38ec4f6a161b426a0f594769cae70769bc6b2669904ec9698f8f77
  | 7, 9 => 0x816d22cc8130b34b80fcd81780ef51e580d3660f803070bd7ffd98447fe08fc47eb5102b7e9acbe47e78efae7e687d3c7e62c7897dd824b97da6eaa77d674d9d7cf70da37cc2e3007ca79f477c8e73657c85f1297bd6da417bca6adf7b9672c97b3657e27b2a79de7a9eb29b7a390bfb797cb9b0796641d9791676ee78ec302a78ebe05e78e7d6ea78d0df7878cfe17b7887bc037881ab047870a040783fe09f77f91bf477c666a777bda0e7778a701c7781a0a37775d73b77496a097732362376f54e9076e3013076d0c1e3769d94c276954fc4765f42f5760fa0f0760c05d675b5539c75976027757b653c7579e84875374540752a5f8b7515aaed7513970d
  | 7, 10 => 0x91248d7d911fadd9911ab41a9022d1e7902116718fb809908f6eb9328f4a04488f3b88678ec56b198ead3fb68e9d7d068e95d4808e902fad8e8f7bad8e29d7d78e0cb6028db72a9c8d7aed198ce045cb8cb5433f8c864a1c8c37c8d08beb11a48ba8ab0e8b1a23268aae30e98a7a9db889fb74e689d0fe838998ffc989537bb58944bb8888fa0f2f88e7509e88d4431e88c3bb4f88b6d63c8856635b8833f5518738119c87303edc86e4d1fc86d960d48687ba56865f7def864345b3861a5c818608582185b1d8b385625aa984c8f4028475d57484439cc984189cf1841371a884117ec08302b3d682f711c782c9e5be82c15270828f2ba38277192481be0906
  | 7, 11 => 0x9e7b41be9e4ff7719e33d4ec9e08b2919df4f9a79debb0569deb9d439ddc6c039cf414049cebfdea9ca75a479c87a5cf9c44bee19c3be8709c14133a9c0c15b69be91c129b2fddca9b2422a99af1f8a09ab8455a9aa5603b9a67f337998e521e99823e4f98c6cc9598bce30c98aa793d989a6e7d985348ae9836ef269826567b9785ee349752bd6996d72ef996d013219677bd2a965c9589964c72dd959ee85895626b31954a07bc9534d9eb94e8795694a61f009492ddb2947cc7b29474261b941f45fe941374cd940b257293f5b43693a54b62935f4f1a9323bdfe93209e1592797e3192646ea3923924e7920b519791ecb7d991ea244691dee9769131fa0a
  | 7, 12 => 0xa8c1fe86a862bd1da84135a5a82101fba7f0b8ada7e55717a7d5fd3fa7ce698fa7cdb22ca78974f5a7675141a748a056a73369e3a721479da7021b01a6ec9c62a6768364a659ddeaa640a41ca6375980a636d769a5f87e3ba5f26df7a5ef34eaa5ef21d7a5e53203a5a9241da5695ebba53f8738a49c6728a4484375a3f6f2dea3e1e4caa3de66afa33be304a31cb54da30f43b0a2fae475a2f4105ba2a0d34ba22ec675a21667e8a1f4e361a1e7ef97a185c2e3a1554572a14856ffa11a44a0a101dc92a0f73e1fa0ca5129a0a0262fa093d74aa0855b69a072054ba03a73baa01086a99f6457389f63ccad9f451bc29f0c24059ed42a8b9ebaa7f69e99c5e7
  | 7, 13 => 0xb88ab25bb833b1a0b82841cfb7c03409b77e14b7b751f800b749d50ab74285a6b72f4b60b70873a4b6c4937ab5e1844eb5df9bc7b5dc167cb59cf503b57ac8adb52bb7ccb5259a42b5170810b4d28f2cb4a3af31b448d8a7b444b978b426fbacb40748eeb3c24a54b390eac6b2e9c169b2e307eeb2ba2b05b2a00218b28f99edb28b9fb9b275c1e6b238fd55b23383f8b15b9b5ab158ad0fb14a7c74b146c193b0d11360b0c810ccb0c74a2eb0bd8805aff9baf9af7e5c2daeb28736ae7a07f8ae44786dae08364cadd5809cadb1d04aad5c62cbad1aed5fad13837cacf3eaaeacb391a9ab7e2dacab377bdcab10afb7aa93f2f6aa816580aa5f8a46a946f7e0
  | 7, 14 => 0xc3fa5effc3f04a81c3e22da4c39e49b8c38d3d11c385b43ec36d5f1bc3670353c35a0575c3101f35c2e577f9c2cf312ec288da54c241f8b1c22fd643c21450dec1f081bbc1a1f633c1438dfbc124aa0ac0c3705dc0a94172c093a4c1c067e00cc0324461bfe71078bf851e63bf35a650bef99761bec1af2dbe4929dbbe0af635bde7efb4bde6d522bde508e2bddd1fe6bda5ba88bda573bcbda425e0bd6f3cb2bd619392bcf03cf9bcc92f26bc878051bc4f4a74bc39f51bbbecc5edbbdea910bbdbb2cabbc07883bb9f5d81bb7b7f1abb5f66ffbb513664bb1e0599bb047345ba5f4a6cba506113ba063fd2b9f6f76eb9cec865b98452c2b93a9098b89ebf68
  | 7, 15 => 0xd130e37ad10ff778d0b92cb0d0b2fbe9d07fa50ed06ac56ad017d114cf8adf10cf7f9174cf73c5f6cf118c2cce3f5d84cdfbffc3cdb7ac01cd43454dccc52a17ccadb7e5cc8df8c6cc67d89bcc5d6fbdcbbfc15dcb9fc35fcb9f0c58cb90c1a5cb549467cb5012d4caa8f2f0ca08f644c9e49c43c96c3146c92d888dc8e2cba9c87c4895c849e1cdc825829cc8122111c80eca78c7a25d6cc7703efcc722d832c71fc81ac708d5a6c6faa50bc6cf4479c6c77440c6ac59e0c69961e1c6765b60c6496e6ac5f87b2fc5b4276dc532c1fdc529e28dc524134fc50fba8ac4f3c18dc4be7211c4aa3351c49e2c96c48b4146c421d5b9c41dae32c40c3ccac403ba14
  | 7, 16 => 0xdf739c23df38302cdf138139df0641ccdef54073de4dbcd2de4beef0de12074addb228ecdd580b4fdd2587bbdd1f7eb9dd09945fdce1941fdcc8f24bdc43b0bbdc0b8b92dbc217ebdba270bddb9e4415db1c1244dae3d806da753f05da70e2dada0a530ad9e0ee8ed984ba31d982c8fbd96a2915d9416795d9137c0cd90ccea5d8df48fdd8d69c0bd80abb2ad809fe43d7f5b952d793416cd7593a2fd734ab98d6ab9a26d69eb6ddd68893a5d6827ea1d5d51448d5cc949dd5897524d58739a4d5443201d5220327d41890d1d40806fed3f92539d3d3e2c2d3bd3c1ad39eec29d35f5289d348fc3ed2c7c583d23889ebd2310868d206ce76d1b1b30ed1356b0d
  | 7, 17 => 0xee874af1ee6efb64ee12c54ded8d83bded8ab639ed217aaded105b43ec65e546ec20b13cebeaa528ebbfb7d3eba52384eb676dd0eb00fb13eafba58beadc87a5ead47602eacca4d1eab44034eaa78c21ea8b3a97ea72deceea2df212e9e08265e9d60efee9c3c2e1e9aaf229e97deab7e975ef70e93d90ece8c7fbc5e8bab8e2e86fe8c2e80e1a5be7af24a2e79d5b38e72b167be722680be71705cde6a67a04e6801e89e6343ff9e5c7f42ee5b161a2e5728106e54da510e542f83be4eabceae4930f01e3a96caee34dadace30df211e2eda776e2c64f63e2c5f762e27b5cc0e2785dd5e1e47322e16bb0c1e067ae13e03c112fdfcf7e54dfbfe2c3df99d6a4
  | 7, 18 => 0xfb91ff20fb870272fb6b568bfb2e4632fa99b34efa5d4e62fa45a830fa120456fa01daf8f9cdc7b6f964d1c6f9530003f913e60bf8ec7033f8ea7c35f8dbc959f8d86693f85eeccef84bdb13f8019784f7f54a0af7813a1af6cffb88f66671a5f63f1f25f63b5758f628b607f61649e1f60f6f16f6028940f5e55e02f5c1194ff5a26864f517e2e5f4d2a7daf4c241aef4b303e2f488d54ef46969daf46956cdf42435d0f41bbb30f3a8a818f396896af3733036f3702408f367d1f7f2d02965f2962ebaf242239cf2010226f1e406f9f1411580f1249f18f1195156f100029ef0d9a7dcf0c49457f0be3d76f060c2f9efdf8af1efc142ddef64fbddef2e9b0f
  | 7, 19 => 0xffae985cff4da10aff123350fe82066dfe6b4daffe69f639fe55b94cfe19f26afde8e296fd6cfba0fd676c26fd03f230fcfb7006fcd1a34bfcbd4b15fc615586fc3bb189fc0f94d2fc019be2fbfc5ed1fbfba3a5fbc1bc8dfba33aaefb98a968
  | 8, 0 => 0x14c25be7147be17a14445611141a2b17140ddc3213ec0a3313b478a212d88d171234acde11f546a611c9fc59117fcfcb111d5c611106cdc71101c9f510eee49c10dff4ad10af5719108a8de8106602d20f88aeee0f1c517e0ed133ec0eb2ba8a0e9e27910e532e160de1f81f0db6ae630cda57470cc838990c9500f20c041eab0ba05b630b203b970b15b6280af1fed60a9f6c030a5133e10a4a18090a42f49509efeca509d69a71098a3f7e097037230907828d08719fb807f0d02407a3890607852a5a076fb91e075d3abb0700687906940e5504be9b5d0499b2c10451cc9a0426a54103e5727603320e780327c54502c40930020fff7e0185e19d002f4827
  | 8, 1 => 0x356a86a334bd92e334bca48e33e1e4f433ac4949336115603263f9b831c32ec3315f0dca311f78a430a9414830797d6f3069bd2d2fc211d62f55b7b22f1583e82ea7d59d2dbb214e2d8044ba2d7c3bfb2d6782ad2d2b64b72c8995d12aa950482a82788c29ac83962900b4f728a5bcb428910cf827d93e002547379b24c639ab248349f2244d7067241a19e72373bfe122b3913a2205790021f40ce0214b274120bd10b4204508b51eb180c41c7f660e1c1160c61c02e4e51b9b06e31b5f5bff1ae156291ac2a53e1a3039c419b15e6819728323196926bf18ed5c0818b98c2017c2485d179ba568175be9b21703b38d169f5cd9161ad833155b070714ffc7cb
  | 8, 2 => 0x50c1bb7d509f8ca34f85907a4f1c75a54f01e97c4d8457f24d2f3c8a4cfebf194cae6cf64c8d80f44c50a0f34b0d465449dfd619490e14d748be36e948a30f48482cc71147aec13b479295b947732a2146d9577146cd9c50465f78f8455fb1d0452bb7f644aae8624433319843cc419643cb072843a4cbbe41cd32dd41a234a6417604ab414c63494131b0e9411da5b7410be4d840f62fdf4027bccd3f1911403f0ac68d3eca17bc3e22f7d83dad5fbf3d41059b3cc117773c5cd0913b8c25f93b6b92a33a9cdd1a3a4a87f93a4949613a41792839c373523889bf72386dc6753860df7e3818317e37fc88ca3797b31a377463e7376a4f69375c328c36fa74a8
  | 8, 3 => 0x6d6ed5cb6ce0bd3b6c96dad26c8deaf36c8cdfa26c66751b6bf2d3266bd02c766b3d020a6afb3f026a04d46d69904ec9690b0d3967e36ec2679e3ab86722ad006716b47367108e5266ea28f0664b1a33664a2e4d655e0be164bb1a686438425e63e033f763e020e463ce023662a89ff7621b7fc5620d6f8d619f6a4561318505611f665760f5b64260c081b76091d258608a602b60364b425f6ce3e65e4e7aea5e471a635dece3b65bf8a09c5b8a9b545b1760205a910ab5592b668a58bcfd2358871ddb56c7b294563d6c9d5619d07f555e780a5516b86d53fb90b3538ed0be532569085310cae852eda10b52b23514526f455b51bfab7251a2f1b551529dc4
  | 8, 4 => 0x8ca877188ca1ca418c8fab938c5ba5cf8c53b6888c27a7848c0b847c8b1d15ca8add29228ac1d32889e60ac889b75f9f8969c355895dd9a18899f1fd8888a3fa881c49d687a84624877f470c8726336286bb2776868acfaf8646d6de85db428985b3ccb185a3bc0f857f37778513d73f84fccbd184d0ab2d836a9b7e83490ab082fc9636824f20f68130b34b8077f71980067e947fbb0c1d7f2d59fd7dd7bdf57db0481d7d82bb8b7c3a52057a7938dc7a51c30479ff8fe978e4f5a276abcfae7673e45e76374ac775a3370773e927a172f58c2c7278be2071e3fb2171cfbe347162e77e704ba83370227bd66fb5b6716ee55b736ea16f056e13b8366dbfad18
  | 8, 5 => 0xa7787976a64e8b36a5ef21d7a5dd0329a54e664ba42a80b8a3ac4ce7a304b735a2878a77a04f7c21a039bc459deb9d439cee05e09c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b2fddca9b0e75849b0132a19a8d182a9a7af97c99d4553f9946354f991cda3d98e639c898e1de9b98c8770b98a7fe43989ed46797de4ccf97a2ad88979476b897941ecf97631862966e67f0964fc4fc95f96264956af0e495546bd094ea21509492ddb29452b81d93080b4c92bd460992a88494928a057692427637923c7675915ed34091505196914b1dc690dec3a290943691903af60b902d5b0c8ffad9b98f66a91b8f0252678ea1b5b78e9d72eb8e3118c78cb80d3c
  | 8, 6 => 0xc90dcec6c8f91191c7fd48dcc7abb727c613a061c5ca4838c5af49adc58557c3c5547d17c52d073fc4cca2acc3753fb4c242cba7c18ac36bc169a7a0c088584ac016ba9bbf942fc8bf75efa6bebd2cbbbe2c3e52bdcab617bd4946fdbcc844cbbab4727aba7a062eba11faf3b9fc0058b8b93da7b8285278b806c79fb800f691b7c3fbc4b7acf0edb7794bf6b6ff2650b6b375dab41a71fab399a266b22b6cb2b1f1f8aeb18aa1bdb158ad0fb15805aab110084db0b06ff8b040f069affa9edcafabcd08af8e44b8aedcf6e2adcd7c31adb8d1c0ad1f9a1cac584a90ab7128a0ab1ee052aaea7c7eaabb0592aa70fe3da8fc3611a8aceb64a888922ba7de7870
  | 8, 7 => 0xe6527f1ce5856fa9e5685c65e5563db7e50d18f3e47a7377e45de151e4386609e3e1ec07e3cc9162e3a3bb46e27df1c3e1f09bdde183f5d5e010dfbadfcb65f5df5c7d15deae0fc1de33e284de2570bcddb2f137dd44ebefdc851221dbff73e2db2c04c2dabcacbbdab6ff36da70651bda067d68da025fd3d963f390d7cf11d9d7c1c93cd7593a2fd753c3f4d6494dafd5e14379d3c303add35f5289d358ca24d271ba71d1e2be24d1c37e0ed175aa0ed111535ad0bc3a17d0ab1f49d03a22d3cf7791e2cf54f589ce16f6e3cdef810bcddc3d11cd79adfbcd10f587cc2257dbcb78c448cb694c08cb41d630cacb121cca965058c98e47ffc972257ac9123a57
  | 8, 8 => 0xfdf4a2a0fd76da79fd1304b1fc4e4806fbcfa734fbadfa39fab21684fa5ed6e4f8efc2edf8dc5f91f8037aa5f63e7977f63b5758f5380deef46969daf44d6af7f2084b3af1dccc71f071128bf029aa86efdc7d24ef2e9b0fee9a4055ee18b783ecc677f9ec9f0221ec907bd6ec663512ec4ae460ebeba476eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feb047504eac36ef1eaac3b0bea5d0618e9b88a37e8f3ed30e8a9e5dbe892c0b4e88d9bf5e76e1fb8e72b167be68136c5
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc896e54bc1d1430ba47a138b03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec96356820c62a89ff74e31041e46d9577144efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5800010532480000006281c400000040402204000021a64100800008521080000000101c410000603812304008a82c60981000000a04880400b20b18260400000540e201000002c8090400464c1028c0802300b182604000045002204000019242900000080e048c1000000919240000003240620000000aa011020015501008c1000000000000a00003240a2000000000000019d4601630500aca2a0b182804000000002103000aa1a0718080000d002880000000000000c000000000007
  | 1 => 0x1c01102000011403880400000301c410000a0590130200000000508480000c503882000348a982604001a30412302000000409102000000002840400008681c4020000324c82010060814091810002816304c0800004281440000000540a201002c82c409810046548304c08000c0502460400000000000000a4a906098100000d121080000b20b182608000e05901304000000000005000000a03880400000b21a40201953040a302000001c091008000006038800000084a104020000058c1209
  | 2 => 0x21209100800000000003000004280c40000002140e200000022805100800010d02880400000001420000004240a201000012203100000000e0088200000a62024100000454c82010000202061020042548404c080292a420260400000180a200008aa9060981000000000002400008081c41000000280e200004c82c6098100000c5310800000000000004010d53101304000018a03100005354c404c1000040502460400004540a2010000014091048000109028824000064908400000000000001
  | 3 => 0x90848000016414810000007024408000002812202000020205101000001502882400000019220000004040e20400002128090100000000000200000a4982412000052501202000018209102000000000842000000000c21000003040a202000000407102000001630481000000b202404000005901204000000003080000000004840400000b182404000000000004000000405100800000042040400000021220200000080a20900000aa07102000011520480800008698a408000005901209
  | 4 => 0x22a05104800011503881000000001c210000045485202000002c829010000000324404000001024412000000109109000029060904800011531481000000018a20000000010d101000022a051010000148404824000060824404000000812202000002c86902000008104880800008480441200000180a202000022a60901000014930480800000b102404000043402204000000c0910100000c103881000002a81440400000000e100000000080884000010503881000000001c2020000000c4100
  | 5 => 0x29a80902000010d01881000008281440400003040a209000002c42901000010d03881000008490a40400002140a202000002c62902000008102880800000018221000000010110400000aa0710400000c10488240000a420a40400000180e204000010a09101000001502880800000302440800000008510000000008408480001484048080000000042080000000c8101000029880902000014d4048200000a620a40800004240a202000000405101000011530481000008a98241200000540e204
  | 6 => 0x86882000000002840800000010220200000000e104000000080881000014940482400004081440200002041220100002120110080000c10388200000000182080000425012090000102051048000101028804000040824412000030509209000002a07104000014830480800006281c40800000000c108000018a09102000001642480800008480440400000000000d00000004208000001010288240000000982100000435012040000182849010000000314420000001024402000042406202
  | 7 => 0x8404000000004212000000081109000000082881000000004841000000018a2080000000c110900000008088480000000484080000000042040000000c1102000000042881000000020440800000000c2040000001051040000000030820000000304410000000202202000000109102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 49 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6020a090602060801060206050706050403020100
  | 6, 0 => 0x2221201f1e1d071c1b131a191118021313131707161514131211100f0e0d0c0b
  | 6, 1 => 0x162d13343332303130192f2e2d2c2b2a131509140b1129282713262509022423
  | 6, 2 => 0x151b25304122400b16082f252e333f3e3d1a3c3b3a392d0238373635201b180c
  | 6, 3 => 0x154f0b212c384a10303f3e4e4d134c4b4a493c4837391c472a1a464544431242
  | 6, 4 => 0x174f134d134b323f0841523d4a1c16432c381f3751221522072807142d210c50
  | 6, 5 => 0x3039544d4d3d174f1c240c3c5016204c393c14232211343e0d3826150e530c10
  | 6, 6 => 0x3b290b2d475840070d1645130e5a34081608414559113e105857304513565554
  | 6, 7 => 0x5f163f0841215a37210d131156125e5d02132c1033545c5513365b
  | 7, 0 => 0x656a74731f7236716d4370366f406e656d4e6c6b6a6968656766656463626160
  | 7, 1 => 0x8649854071843b728379826b8136806a7f7e767d7c7b6a37657a3b7978777675
  | 7, 2 => 0x91904069836a4e6d307b368f8e8d368c138b78368a6f89847e6b4e6b6b888777
  | 7, 3 => 0x6c9a8b995998369796908a1336707837626b953b7f788c6a872736949378926b
  | 7, 4 => 0x36368c409e6a849d9c70956e799127696f6a169b3b6b3636366572405993907f
  | 7, 5 => 0x85a6703b9c98836d366b9d7b9d78954e3ba564a4a365a24e3d76a198a0719f90
  | 7, 6 => 0x728e659d16ac8c848bab7d27897da4676919aaa9a8a34d587da76b9576834ea3
  | 7, 7 => 0x68a7b5b436b3709d099e80827f63b236b16b09363669b0906faf72ab7baead09
  | 7, 8 => 0x733a6c6d94877b3bb9368b3b40407c9d6d66a37db89d6a9bb06c6668b740b6b0
  | 7, 9 => 0x789087b56d366ba3b0409c8536847b60766f766a378e76b2369436633bba8b80
  | 7, 10 => 0x369eae76bd84ac836dbc6a796a67b58b6a639436366f6b4e661fbb6291aa889d
  | 7, 11 => 0xbf71944e361f364e8e874e6a6d7c40a536a96cbe85a34eb19dac95b049917b98
  | 7, 12 => 0xa46b69788176a83790b68c8391ae917d7b79848084957f6c7c36769d362c696b
  | 7, 13 => 0x6a6fa37879706aae6c704e78bb68c28c3b6cbbbfaa6a956c7c647f16c16dc0bd
  | 7, 14 => 0x76c56b6b8fa3a07fa18baa9d6a3b68361f704e674e2c279b856bc4696a85c3b9
  | 7, 15 => 0x7f27c891c76cbf40364043c2368794ae817d0909c236be6c9dc687bc87797c93
  | 7, 16 => 0xcb956a80688c9d27c4a991ac6dc0ca3b1969b79e78c58149788cc9a88c8c497d
  | 7, 17 => 0x958b746995b78143614949c336a0636b3d4037b2cd37bdcbc93bcc70706b376a
  | 7, 18 => 0x1636cd3727494da9716f937b306d7ccda736686379ad13668b65273b092c6d70
  | 7, 19 => 0x1f4e69c66fad946f40c26c83b06a65817c7b4e6d7d1f9a65cc6a6f77ae3bbc6f
  | 7, 20 => 0x366bcf7c4e3bbeb0ba407baa9d6a71a38472784e6d6bceca6a406b653688adbc
  | 7, 21 => 0x273b95846b7b937b7b876b8b4e6384847c6a72833b8b59749595b8b0c893c6c4
  | 7, 22 => 0x9d9d367badb0903b9172a16aa78749bf6894167b654e366ad0874340ad77208b
  | 7, 23 => 0xb0a39076d19d90a12036c884af6b7f6c83913693718b8ca3b287a9813bc2376b
  | 7, 24 => 0x789e969868274eba604940abbc6a3d597cc78cc67c7cd26f846b91848c367884
  | 7, 25 => 0x667f7619694d68a2ce95706b726a699a8769b0a3ced3cd9da3a7702c7c76b871
  | 7, 26 => 0x954e81aad47c93a3aa80854078997d8c3665c43bca409180a02ca49e836c6d9d
  | 7, 27 => 0x958b6e689d6d8794366b8ccb276b67897d63706fad68793bca6b665974b56a85
  | 7, 28 => 0xce91cd68a936a171707fc29b83409973786c9db13b276b0936b0367f6f8b27aa
  | 7, 29 => 0x7864867e848b6979367f6b846a84af20866b7d7f664e61c68c7b909440696b69
  | 7, 30 => 0x6a60493b6d9820ba3b669d709d6d81a87b3784906c499d3b93846f7b494d6a83
  | 7, 31 => 0x7c907dae274920b56d886d956f6b3b6f6b961f8a7866366b55224244aa6aa136
  | 7, 32 => 0xb58c68593b7cd573596ac7957ca57bbc7d849d907b6b6d907ca098726b91438b
  | 7, 33 => 0x70863783d6c1a36d273b6b657d836d7ba3c9a3b640689d3670af9d364e36a398
  | 7, 34 => 0x9cb79b687956fb75963a77bae3d7c6ab96c82c08b76686564b8276083786d8e
  | 7, 35 => 0xcb097c7c93956b16874d69c140a0308882d8afad1f6ba7ad79c0c381ce90d7ad
  | 7, 36 => 0x59276caca2c236c68c1367b0c97d7fd9846a8bb0a3277d09c2a3b0c3206c408c
  | 7, 37 => 0x8bbe3bc16b8f36aa8a6a9836787b7219b06979da9e7884ad13408b7c40659169
  | 7, 38 => 0x6da08c6ac2b07b98706a377fbdc636769d6d656098956c80
  | 8, 0 => 0x2c98e4b4e040dbe5e4e3dee2db3bde406adbe1e0df954ededddcdb27db6b2c4e
  | 8, 1 => 0x71eae5ebea40a976b4e3e976e7e2e0dbe8e7404036e69ddf40dee53be1e4dedc
  | 8, 2 => 0xb5de9db42c4ee527de40e0dedede7283e82c40e94ee9b5ea49e4b4e64068e7ec
  | 8, 3 => 0xe2eef0ebe5dbe42ced40dcefe0dbb42cebde40c23be62c402ce776eee8dcede2
  | 8, 4 => 0xa9e72cdceade2c402c844ee7eddc404e4edf76e876db764eefa9e183b4f168b4
  | 8, 5 => 0xdc2ce9e940e83b76dee9e5eae6e0eedcc2e776dbea6bdeed7feaeedfdbe04ee1
  | 8, 6 => 0xdcdfdedf2cdbdc68dc2cdbdbe6a9dbea68e4764ee7402c9ddbdee8e276e4b4de
  | 8, 7 => 0xedebdcb427dbdcedefb4ed49de40e5f2e7e3eee640e3e9e31f65dfe5dfe6e636
  | 8, 8 => 0xefe24ee476e740eeeadbb4ede740a9f2e1e2f1e4f0dee3dbe8ebb4764edf4e40
  | 8, 9 => 0xeb40b44036db2cdeb4e540b4df2c98dbb4efe049dc4e40dcde6840dfa9deef2c
  | 8, 10 => 0xede476b44ee236f1e0e9714e76f040dbe5e6e876e9a96ab44e40e0659de6e2de
  | 8, 11 => 0x76e636dceddce4dc40dcdb6aeeee49f272e98340eedded40e8b5e740ed65e6e6
  | 8, 12 => 0x40e4efec2c4eefb4db40de2ce3dcdbef36e440df4e98764edcef4e3be9eee7e3
  | 8, 13 => 0x6a3bc2efe749dde5b4dbdeeee0ea4076edde2c40e740c82ce97676ef76dbe609
  | 8, 14 => 0xde40dedbeb2c9de976402cde36f2e62cc8dda9e90965e8e8dce2e636dbdeeaeb
  | 8, 15 => 0x406540b4dced494ee84eb4b4e576dce09de0b44ee5e549de4e7f36e040e0efef
  | 8, 16 => 0xa9efe3eab4dc3bdfa9e4efeca9eddcf040e298a9dbea6840e24e3be2e8dd7fe0
  | 8, 17 => 0xe3764eea1fe3dfdbe7b4dce240ec36
  | 9, 0 => 0x49497649684e4949682c68684e494949404949684e4076494068496840686868
  | 9, 1 => 0x496849
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 6 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 10 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 11 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 12 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 13 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 116 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 116 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (10054438487165820888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129549__k11_aux

theorem PEqualNP.Outside.V_meta_129549__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10054438487165820888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10054438487165820888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129549__k11_aux.upper, PEqualNP.Outside.V_meta_129549__k11_aux.lower⟩
