import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129323__k11_aux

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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf00f0f00f00f0f00f00f0f00f00f0f00f00f0f00f00f0f00f00f0f00f00f0f0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x500505005005050050050500500505005005050050050500500505005005050
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfc0f0f00fc0f0f00fc0f0f00fc0f0f00fc0f0f00fc0f0f00fc0f0f00fc0f0f0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x550055000000000055005500000000005500550000000000550055000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff00f00f0f00000fff00f00f0f00000fff00f00f0f00000fff00f00f0f0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x5c0d0d005c0d0d005c0d0d005c0d0d005c0d0d005c0d0d005c0d0d005c0d0d0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xdd00550000000000dd00550000000000dd00550000000000dd0055000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x555005005050000055500500505000005550050050500000555005005050
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc0fff00fc0f0f000c0fff00fc0f0f000c0fff00fc0f0f000c0fff00fc0f0f0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xc0ddd005c0d0d000c0ddd005c0d0d000c0ddd005c0d0d000c0ddd005c0d0d0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 4), (20, 4), (8, 12), (8, 24), (28, 12), (16, 24), (28, 24)]
def r1sG : List Nat := [0, 20, 8, 8, 28, 16, 28]
def r2sG : List Nat := [4, 4, 12, 24, 12, 24, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [30907054687236]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x84e78ec
  | 3, 0 => 0x88f3a05863f010e454b4e6324947a2ab1b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080c44044422002200000111188880000044004622000010101010
  | 0, 1 => 0x11000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x380335733603350350433023
  | 4, 0, 0 => 0x3503
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b7ae0de48e952
  | 0, 1 => 0x50
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd1ffe17d00f417
  | 0, 1 => 0x68
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (56, 24), (32, 40), (56, 40)]
def r1sG : List Nat := [8, 8, 16, 56, 32, 56]
def r2sG : List Nat := [24, 40, 24, 24, 40, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [61814110427160]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb19ab676
  | 3, 0 => 0x90edfe5c6b68f5ef57235c53466e2b35
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40004000400060200000202000000010100000101808080800000004000400040004020002000000000100000001000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0x771ba8da86d03
  | 4, 0, 0 => 0xea3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x14b13e2ba28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x372cbfc8d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_28

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (20, 4), (8, 12), (8, 24), (10, 14), (10, 26), (28, 12), (30, 14), (16, 24), (18, 22), (18, 26), (20, 22), (30, 22), (28, 24), (30, 26)]
def r1sG : List Nat := [0, 2, 20, 8, 8, 10, 10, 28, 30, 16, 18, 18, 20, 30, 28, 30]
def r2sG : List Nat := [4, 6, 4, 12, 24, 14, 26, 12, 14, 24, 22, 26, 22, 22, 24, 26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [33114701431812]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 29
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6ac300ea
  | 4, 0 => 0xfde6c5a7fc634603f8650176ed260258def16efbdccc66dfd67a62ecce96bb23c47c7e49c454ac5ebbc10e97b8ae3f5eb2b307adb1fd2af5aff159d4aade1eff87b37cba65e3413a63a7ba1b5d00bdc15473676a470e29ed3bc70fa53b65a3ee2d73ec1c24531d1e239d406619065d3c07b98cf0
  | 5, 0 => 0xecbe9476e374b20ec9b6fb73bc639874aeb30c78ad69f779a757d74d8f1068275863723657ad957e4f93a7ba3c68d6453bc9e20836e74ff5
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888955540002aa22aa2550055000a0a0a0b54000002828282844445555
  | 0, 1 => 0xa0a0000001540156aaaaa8055005555aa00a00000015556aa82aa850005000
  | 0, 2 => 0xaaaaa0a1511151122a2a2a280110011aaa0000141014102aa2222255440000
  | 0, 3 => 0x2aaaaa80550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x31441499027431032434481431020409dca4340814105e743142e4688274604ea432c27421c6a4308e34325074314834
  | 4, 0, 1 => 0x344414304f94310354304f84b91e742040a4312c14104ea4330274312a3431034431c6e42902a4
  | 5, 0, 0 => 0x609dc973102753102752992409d4c409c6a0310e34310413a988141d40409d4803082743102f3a98813b940629028d310275
  | 6, 0, 0 => 0x310274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xad62ff84edfae1f80e7be180f184ad7b
  | 0, 1 => 0xf1841e07fffce1fbe180007bf1fce180
  | 0, 2 => 0xff84ede2af7b1205f184e180ede2ed80
  | 0, 3 => 0x1e7f1e04
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbd62fe50fffacbf8ca50ca5035afbdef
  | 0, 1 => 0x34003407fff8cbffcbf801afffff01a8
  | 0, 2 => 0xffffbdeaff720005fe5035aaff72fe50
  | 0, 3 => 0x35af3400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 26 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 26 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 26 then wireAt i else 0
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
  | 4 => 20
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc21c6c3f2e9efd5e2cb3b5ce17a4c91dd7fd24dd3935756a71b4180a66564c8943eba598dc4b6198d0ed9613f3835163e82585e3d4dffb63b7663c02b6f23c1221fd8591b7d80cf1455d90d09119128
  | 5, 0 => 0xe7827bf7e17a4c91c84f0f718908f2205afd4e8e571d9d084f658861360efcfa30321bdb268f641116db9074
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000a100841000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x82005a8d340a208
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 24, 25)] (by decide +kernel) (by decide +kernel) low_56

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 4), (20, 4), (8, 12), (8, 24), (8, 40), (28, 12), (16, 24), (28, 24), (56, 24), (32, 36), (32, 40), (52, 36), (56, 40), (60, 44)]
def r1sG : List Nat := [0, 20, 8, 8, 8, 28, 16, 28, 56, 32, 32, 52, 56, 60]
def r2sG : List Nat := [4, 4, 12, 24, 40, 12, 24, 24, 24, 36, 40, 36, 40, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229402600452]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8edf2951770a411c2e5b6ebd1e3c2804
  | 5, 0 => 0xce11fda88a6aa157872987d51edfd11c19c518d4020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800000088000004400440044004402222222200000000000111100001111888888880088008c444000044440002020202020202020011001100110011
  | 0, 1 => 0x1111110011111100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x58714326145104432104
  | 5, 0, 0 => 0x582615526145056144526715052104526105
  | 6, 0, 0 => 0x52614
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6831bcfc0061dfd0f9e2a288e43
  | 0, 1 => 0x39fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7235fcf843e37f84c1c8a89ca03
  | 0, 1 => 0x35fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 13
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe8951503ce5726d3b2f9e7e0a025ba7796281ebb7b30a602729331ec6271d7225773081e4a652f61459578df3bbb95d40d8a2978
  | 5, 0 => 0xf8f3d38ff07aa1cdefd9b35ed3febf1ad0aeebb59e6391f790cbf55b8191c8d2789b6152729331ec69d022d767c4e5854a69f4f64211f51b27253feb1b2067e0099c5c18037515a8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841010210000001061010a10106100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4609ac688
  | 5, 0 => 0x3379bd9ecf67b6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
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

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (3, 7), (5, 4), (20, 4), (5, 7), (8, 12), (8, 24), (10, 14), (10, 26), (11, 15), (13, 12), (28, 12), (13, 15), (30, 14), (31, 15), (16, 24), (18, 22), (18, 26), (19, 23), (20, 22), (21, 23), (30, 22), (31, 23), (25, 24), (28, 24), (27, 26), (30, 26)]
def r1sG : List Nat := [0, 2, 3, 5, 20, 5, 8, 8, 10, 10, 11, 13, 28, 13, 30, 31, 16, 18, 18, 19, 20, 21, 30, 31, 25, 28, 27, 30]
def r2sG : List Nat := [4, 6, 7, 4, 4, 7, 12, 24, 14, 26, 15, 12, 12, 15, 14, 15, 24, 22, 26, 23, 22, 23, 22, 23, 24, 24, 26, 26]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [34218524804100]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 19
  | 5 => 195
  | 6 => 172
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901fa6f3310f0139a53e4251acad4d7693fb6fb6bbab0370aa5afcdc175950713258c05bc96878820257fc8a37f7422c13569105b2565c6e9d25138d74c3496e5601e489d4d1c77b5a0
  | 5, 0 => 0x41f0a53841b2d5c241ac86d54075eaf93fc886523e9f808b3d54df5b3d1d0a083d11f78b3a7edc9039ccab94394840b437b700d3378c1b0b3710c55f366c5fa336348a50353bc68332f3ca583248e3cb3046a0372ff524522fe31b1a2db1a2422b50faa82aafdfd824903f0c24687af021a9b33f2126655c20f2fdc320d08b5f203054331de835521d6765691b33337819e0f13419db30fb18b1d45c17a54eba12b8f31612393b4011bbf7ff110fb05611031c0011029f640f9e18eb0f746d280ef46d2c0caec5ce0b12f7dc0a061bcf095804cf08d8769f088bed700776a8b9040cdda202a915d4028c45e6025dc5c701ed996f01e046ec01aacc5a0174bb57
  | 5, 1 => 0x9fcbebc39f9c3f8d98b3bfd59791ed7c937436b091b85fb79190bb50907c5565906efd648e9ef2428cf3f1128c5e27708bb9282c8acfdfff88c0f0ca86f37e75867e55408673f04583e9b24f80e69f6b8070fc6a7cd6ad037c75ba15798e19927977217378f2baf978ee2b60783eca5c7777156574fc4aaf74f8ecc374525d3974125ffd7368a1d67028f3f86fc178286d2c644c6c6f13c16a0382f465463a1e62d17301623f718660d4af395f5666af5c416e755be8f3495b8117fa5a86d98758f770b155b3937e550d7fce54384cd053d496e153378601526e3f6d51e7c3864f7473774eb590ae4d3ea4bb4c06f15e489028af4589261b4270336841f7bea0
  | 5, 2 => 0xfaf7c734fa4be1b4fa1c357ef92e3718f7c6d60cf6f65b19f489cb05f333b5c6f1edd6dff0370f67efe49328edf42ca1e8da3e77e773e703e5632a44e41f8a9ae41e6d9ce3965bc3e00cf3ffdd370ae2dc1359c2d9652b0ad8e41a5cd4eebb83d32203add2179f21d0dce8c6cfbd835cced2532ace063bcbcd411603ccf0f714cc8c6549cc1e6727caf4af09ca294ba9c5b05e42c48378e5c45c7012c36bcc95c26a5805c10406e5c0d32909be82b3fdbe19dfc8be11649fbba87392ba1b872db9d65ca0b7df3fe1b4ac3f05b1873cb2b1503435af81fc54af7e9e68ad6a8bd2ab287fcda7680dc9a6f4c566a6c2bc93a5781b63a5404610a4f6d530a1afea60
  | 5, 3 => 0xfff81154ffc03c01fc8b13ba
  | 6, 0 => 0x5c34cd135aa3dacd58ee850b5606e488556b85ef54b1cb12526e3f6d5171b7b950ce08e54fb414b649a52f424975830c43e3189343932059428d03543fd137863f4a3df73f1826db3d11f78b3c94afaa39ccab9439c2a12f36233901355995d3315e8b5630b117c62e71161b2e0794482c4f21532bfe5f4f29bbdef928ff012d28af08f327bebc3027b9bfe125bdec562515df9724d0b50a2216817521c6893b1fe940211e69702e1e2ba0b81e2551cb1ceeb5ef1c4151481b2ce8521b184b81151f25271495c97611bd14fd117a9c78105d54730ebdb6db0e6dbea10974d4bb092faa2e0728aace0726d53005f03954028c45e6019d2ee600dfd255001d64ce
  | 6, 1 => 0xb7f6a156b60215c3b4cb79e7b34c7e7bb331484eb2b1ba1eb066581eaf19960bade2fa2fa99b710ca999d8f5a2b1593da15198b3a0d53b089f5f58909e13164a9d7cd1db9d4bf3ff9a8a2f9599c05aac94580ad791223d35906efd648df8ce198bf7695e8b2aac9d87104e61867e5540839f2b3c7f95d5887f2d989a7dad93bd7d2e058d7cab4ef27a66340b79f17db178a547bc776eabe0764585d5736c0bfb7308fdf9712a8d656f89a1c16e312aad6c6f13c16c3d0aee6c22d0496be43cfb6b17bd386af269be6add4a646ad94e7569abef5a65463a1e65168de863f4caac62ecbb3b62c36fa262446dd561b03f6d6011f9b35fb0335f5f84236f5e2e0e30
  | 6, 2 => 0xffbd0d8efe96cb13fd9f3052fd6bc8b9fc8b13baf9818a2df7eebdabf4e7e3c8f2c3a399f16c2f4cf1063df3ef362d54eea19148ee9983a6ec16e3e1eba23326eb85ca54eb523aecea4f2e78e67ee6c5e5514195e214b9b9e20eb7c4e0ea08dede666465db6fe451d6950074d4876499d36f260fd1cf2b62ced2532ace52c4facd39c9f0caea9644ca3a6bcec9ea7394c5375be9c5261936c12e99ffbf55ea1abce62531bc0693beba91efa4b982c026
  | 7, 0 => 0xf178adaaea902df2e39fa026e269044ad7376358d5d7a2ceceef2316b41bdfa3aacb8ff0a78f0814974979bd92b4184b62f72036599be9b2569c8b90564c9356258c480e090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafaaaaac0c0c0c0ffff00000ff00ff0f0f0f0f0ccccccccaaaaaaaa00ffff00
  | 0, 1 => 0xf0f00f0fff3030300505555500ffffffaaffaaaaff0000fffafaeaeaff000000
  | 0, 2 => 0x33333333f00ff00fc8c888880f0f0f0fff30000030303030ffccccccff00ff00
  | 0, 3 => 0xf0f0ffff0000f0f0ccccc0c0ffffff00ff00f0000000ffff0f0ff0f0fff0f0f0
  | 0, 4 => 0xffcc00000f0fffffff00ffff00ff00ffcfcfccccfff00000faaaaaaacfcfcfcf
  | 0, 5 => 0xf000f000ff000f00f0c0c0c0fff0ff00ff00fc00fffff0f0f0f00000ffffcccc
  | 0, 6 => 0x33333030ff00cc0000ff0000aaaaafafffff000fc0ccc0cccf00cf00fff0fff0
  | 0, 7 => 0xcccccfcfccc0ccc0cccfcccfff30ff30fcfc000000ff33ff00003333ffccffcc
  | 0, 8 => 0xffffffccff00fff000ff00f000cccccc0000fff0ffff0f0f0f0f000033303330
  | 0, 9 => 0xcfcccfccfcccccccfffc0000ff00ff33ff0fff0f0f000f00ccc0c0c0000f000f
  | 0, 10 => 0x333333ccccfffff0000000ffff00ff0000ff0000000f0ffffff000aaafaaaf
  | 0, 11 => 0xff00ff0fffc0c0c0f0f0c0c00fff0ffff0f0f000000ffffffcfccccc00ff0fff
  | 0, 12 => 0x3030303ccffccff00330033000000ffc0c0cccc00ff00ccf0fff0ff00f000f0
  | 0, 13 => 0xf0c0f0c0fffffcfcfc00fc00fffcfffcfcccfcccfcfcfcfcfffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa581014101c1954101c1144260c092422203834203c10140a3818140e0c10c4100c10d4060858c4100c10b4140c101410241824101c18640a08084406080804
  | 4, 0, 1 => 0x2008099430203824101c1974
  | 5, 0, 0 => 0xaac18202aa8da904055427200c0a8806080a654a0809434a70402025142a002512285208c094544401812ea144210609429006800a903e0809e5100c1013ca144033a054e11100c0a9b060809a5
  | 5, 0, 1 => 0x6c0c10134a14883029142830c05aa85200c1345664018202a141b20291428340c40a8560bc30150ab818202aa01820231429006b40a85201c18650a0c10b48a0d4820231560806080a8510800945
  | 5, 0, 2 => 0xa0df0148a141b1040555105204ba85200de8150a4108304a15e030249429106046285202418250a2038304a21d830405429b06180a850e0c12450a0c10174a2018202e55438100c0a85200c0b75
  | 5, 0, 3 => 0x38201812ea94403040554080404a28852080945101c1a904a201860269428806049285100df0150a4100128aa0888060542a506080a91100d481506180a434a148037e0542820250628506049245
  | 5, 0, 4 => 0xb2c10194a14403920542af040642c7100c10150b1818202a1503102514291200c0a8506080c550a2018188a40182030d42ae0404a2c220080c15444018602a14803042d5283025cd285200c0c05
  | 5, 0, 5 => 0xa2270302b3480304054283025c628562080945100c1016aa14d83040542903a04a28506080b55442018202a40097286948080e0c1285222009450a401821aa88182029142cc06080a8506046445
  | 5, 0, 6 => 0x100c10134a704030c054c0852080a9b06a410154a0c101a6a14d833a0540080e0c120806a4097520a4101a4b4440304054290060a828304046355544148602a148039e05610806080a854a080945
  | 5, 0, 7 => 0xa080946aa144012e5142812e512290068009a50a4038228aa8429040541820230d285100c0d75444018202a201d6040542912004a285315410150a0c10b6aaa948202916a030405aaa5061809a5
  | 5, 0, 8 => 0x222018134a22c83040542830c04629820a410150a403832aa1484f025161080404a2854a0c09750ac17be02a141820361429b0404a2900c04a1a50a4009228a1483e025142b86c0c0a8521381815
  | 5, 0, 9 => 0xa403832ea16f83040551100404a285bc2018150ad810128a4019d02694403ba080aaa20080a650ac0101b8a2010128694403b6080a8522d818150a40181aea201a90c0548030406d282025121a5
  | 5, 0, 10 => 0xa201ad02a881af0405429b0604ba850c04a24544401be02a7018202314283025daa85100d00150ac17812ea41001286958225e080aaa20a4e8154a0c10134a141a0029142e104070285200d1815
  | 5, 0, 11 => 0xa0ce8148a0c1016a694403025cd2aa201d48250b7880302a201820391582f0404d283025d21a50a9418602a14c2f04054803c604d2900e0c11a58c0c10134a44803026942830407128510180945
  | 5, 0, 12 => 0x40181246948037c04d285060808c5
  | 6, 0, 0 => 0xa0c10148d5829006080d36001480602514291100c10160a404020251829006bc30160a40186025182900404a2460a4480806058290760c101600a04030405400806a41015001480340054283cc080a460a4018203958803ac0809a6
  | 6, 0, 1 => 0xa20182025182cb200c101600401812e697405200c1016001410128914005222018150a0d782029182830404a2460a40182039d8e05200c09760a9480304059405200809460a41482025182900e0d48265414803025d8290061809a6
  | 6, 0, 2 => 0xa8880304058291200c1016001482002515510060809a6001528304054290068009460a401e604058288060809a60a401820329a385200c10160a0c1014869829006080e0621a418202698005100809450a410020251828806bc1016
  | 6, 0, 3 => 0xac01af04058290d40c101600148070609429006a40976a214803040582b0200df016001489006056105200c10160a40d83040594056c0c10160a4018202d58290100c09760ac082f040582b0200809460a401812e918e10060809a6
  | 6, 0, 4 => 0xa401d604058005200c09252020182026982e106080a460a234830405800506080b550014403025d4803040521a638148030c0582e906080a460b2c8020251829006080d260ae080202519505200c3016001582f040540050604ba45
  | 6, 0, 5 => 0x3814403040582b0200c0976608880304059505100c1016504018202698803520809a63814182029188030404d1e65414182029182eb200c10160a41b030405950520a410160014d8304054010061809a50a60403040582900404a4a6
  | 6, 0, 6 => 0xa4010128698290076c10160a401a90c058298200c10160a42c83040582905e080946008880304054290100c30168414802025180056c0c10150a4018602918008060809a5207c18202698003040521a50a43603040582a5060809a6
  | 6, 0, 7 => 0x54148033a059405100c10160a201a904058288060808c64a4018202698e10100c1016da148030405940506080a460a0d482029188030404d53600144030c05400506180a450a2018202918290077410160a4308304059810060809a6
  | 6, 0, 8 => 0xa4018203918290d208094600941820269401c100c101500148012e51429007b810160a401af025d82900604b9460a4018203058288075410160ac08030c05802a20a41015a8141820291951006a4101670401820269829006080dc6
  | 6, 0, 9 => 0x40101286942903e0c10160ab0803040588035e0809a65040403040588030404a1a620201a90405829006080a66381480202519505200809460a9c80304058290060808c60a40182027982b0100c10160a401812e6982b006080a46
  | 6, 0, 10 => 0xa401012905829006080c860a4018202e5940570401816001418202314283040526060ae040304059505360c10160a401d50405aa05200c10160ae01820291829006801016
  | 7, 0, 0 => 0x50148030405829006a4101600148030c054290100c10160a4018202918010060809a5381480304059505200c10160a4348304058005200c09750a4018202698005200809450a401af04058290060809460ae0803040582b0200c1016
  | 7, 0, 1 => 0x144030405400506080a45
  | 8, 0, 0 => 0x5200c1015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8fc3c8c0c000fffd01053007f8af0f838ccec7065a8ac2c03f2fd0
  | 0, 1 => 0xaf0d7d7ff0f83800703c303f2fff5bfac3cfc0d02fff8fc3cfc0d000
  | 0, 2 => 0x33138f9acff807cc8c40450f07c7ff0d0102303838fced706fc0ffc0
  | 0, 3 => 0xaf0ffff0002828ccec000fffffd0fc0f8000002fef50f2828ff0f838
  | 0, 4 => 0xfced00050f2feffc0ffef03f003fdcfc706ff0d010fe8fc2cdcfc7c7
  | 0, 5 => 0xac0f800fc0d7c0ac0d000ff0ffd0fc0ff00ffff838af0d010fffd716
  | 0, 6 => 0x3313838fc0d70003f00105a8afeffffd0178cec006dc0c7c0ff0fff8
  | 0, 7 => 0xccec7c7cc0c700ccfc707ff0fff8efed01003f28ff00028e9fceffc6
  | 0, 8 => 0xfffffd6fc0ffe803f003800e07060002fe8fffd7d750f000033038f8
  | 0, 9 => 0xdcec7c6eced706ffed010fc0ffe9fcfffc750007c0cc0c00000f0007
  | 0, 10 => 0x3128f9cceefefac0d000fffd03f0002fc000007c7ffff8105afac2f
  | 0, 11 => 0xfc0ffc7fc0d000af0d01053f07ffaf0f81000f2fefefed71603f07ff
  | 0, 12 => 0x10100c1cffc73f0310039000002f8c0c70603f0016afff83f0300038
  | 0, 13 => 0xac0f800fffff3eec0ff00ffefffeeceff06efeff3effffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaa4240fae526fff0280fff02bf0fafd7fcfee7260a8a4240fafd40
  | 0, 1 => 0xfa0000f051ad9f055bdb0fafd7f0faa424f0502bf0fae526f050280
  | 0, 2 => 0x30118d9000fd400faa424f050280f0502800001859fffe7a6f05ffc0
  | 0, 3 => 0xfafd7f000fd7fcfee726fffffc0f05ffc0000fd7ff05fffffffffff
  | 0, 4 => 0xfff0280f05fffff05ffff0fa003ffffe7a6fff02800a8a424fffe7a6
  | 0, 5 => 0xfd40f0502800fae526fffffc0f05ffc0fffffff0fa0000fffe7a6
  | 0, 6 => 0x30118d9f05e7800fa00000a8a424fff02800fae526f05e780fffffff
  | 0, 7 => 0xcfee726cfee726cfee726f05ffd9cfe02000fa187f0001859fffffe6
  | 0, 8 => 0xfffffe6f05ffff0fa003f0fae526000fd7ffff0280f05028030118d9
  | 0, 9 => 0xfffe7a6cfee726fff0280f05ffd9f05ffc0f050280cfee7260000000
  | 0, 10 => 0x1859cfeff7f0000000fff02bf000fd400000000fffffc00a8a424
  | 0, 11 => 0xf05ffc0fffe7a60fae526fff02bf0fafd40000fd7fcfee7260fa003f
  | 0, 12 => 0x3010080cfee73f0000019000003f0fae5260fa00260fafd7f0fa003f
  | 0, 13 => 0xfafd66fffffffc04ff40fffffffcfeff66cfeff7ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 111 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 111 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 111 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 111 then wireAt i else 0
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
  | 5 => 124
  | 6 => 178
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x80f5f3fb7dc4bb157d11fdda7cd46ea87cab8ace7c499c9e7ac4b56e7740fe2d75611ce6719a64316af269be684073cb623a5b1f6208524c61a53b47612db62360bdb11c5b37eecf5b11817c5ae1d5465adeeb92599be9b258a222a7554f6acd53f9558e50b395ce50329cd94f8e5b594e613b16483986cb476d8a02434bd7e8391b61e632dd3ee92f97f2f22d9a646c2ac768f929ed984f27b640d826b1e4b4251c710124d0b50a21c9a6ad1f16380d1ef72b591e33f1491d85073f1ae126f51a9bfc6819cfff9f19909b94179b6735171a6e4015a17f0d12a81bdc11bd14fd10af5343106dbcf00eb8ff550dc07dda0871e9ba07885c5b0726d53001969f9b
  | 5, 1 => 0xfec88cdbfcf21c8efbbb80b2fb6034bbf981ff3ff8578d44f5f8dfbcf2997f87f2565b18f178adaaf03d9665ee97cd85ecfc55ddecc6ab02ea902df2e8281ba0e7bfa2fae46cd8a6db59c1c8d844b106d7376358d2abdf32d20669b2c49d9a88c455e448c41e0c58c37bc06fc305114ec1e36d3bbf48007bbc253138bb5fe2e5ba0858d5b6dce9aeb5213178b497cec7b41bdfa3b3429a87b31fd91daef73238ae8e567caaa6aefba80eb280a63a8704a5b4fad9a57d1fdca50e54cf9f652053987ca09b95bda0749536e0db94b5e7e692b4184b8ee365ce8b2aac9d8afe8752863a44c283acf4d283511de181b3d79c
  | 6, 0 => 0x6029e0ea5d0a1a1c5c2e13b05b4f406c5b37eecf5ab570fb58e6f25c58c2679458af978457f58c9057647bd9573d8064564c935655e50f0853b9c92352b9fb64522a38b651c075564f6aa5084f6731104e94281c4c6898454c67d2ee4c17dab44ad7f59e48d4e29647f675d247dfadaf47bdfd5c472e25f746261df444686d62433f09704188c1e53f63e2d239fbe7e934868e8733d80d6532d3405c328c56872fe39c9c2f7dd14f2d3640172d2c60c42cde55712b00d0ed271f89a224daf21d1f16380d1e50a10f1e3bac671dfa2eb11c27b8bd1b578f6c17b54efa1463a74f129dfe450ae759fb0a03e2b50713412c042f0bce03732ac5002ac17400030188
  | 6, 1 => 0xbfe4b3a3beb7bba7baa62ab4b9e3b15eb799c159b6ae09a1b58372c9b53566ecb32f8d75b1ed5575ae7f34a8ac6dc52bab95585aa9e72701a84eabcda365da49a2ce3168a25fa3a0a252f922a096d74e9ff48b659fd341cf9f9ebb499ee863539eb86ca49d5a4f729bc0cb71992ad461992a284c97d8addb9643c063954642498f5b40ab8d14c11b8ce78f538bf0f62389c5664c894af979887f5fa987e5e86686b042d18508766b840e858a82dce69480abcf997f5dffb97f162ddf7d809bfb770f4e3f720130e671afabd170300e636f92c96d6f841bfa6f367d346aba946b69478eab66bb133665d90366656abff2650d8ca26432baff62f720366237c024
  | 6, 2 => 0xfed8b612fe97d72efe66fc6bfb6ff64ff93d6d4cf7af5776f609668af51082ecf414f67ff414322bf40ad7a8f29234f3f1e8a254f08c5b7ced2257f0ecfb3426ecd1f6daeca7b9d2eba9b53be9a3dbc4e7a5e338e743f508e5c07ab4e4568cdce05b7550dfbc71a7de17f42addad7359dd15b590dc94bc9bdc45315ad9c98d56d96ae784d8d3f1efd8534a6bd8344ba8d55cb1a2d33acc35ceef2316ce060c30cd02aab6cba2ea2ccb3a316aca5afc2cc9b67325c9a0fae6c4ba6a74c203e708c174aab4c13b0927
  | 7, 0 => 0xc3e14ac6b98e8086b762f0af9dcd98c68fd54a877f5dffb934b0cb8f2c35619121a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x609904000a0388018a071001000e20028004400d00288000c071002148420001014400c80088018a01100000000010880c400d02148061062900324c820000000000c831080004071000180a20082990400c80188018a03100214c8200000142029103880202641002140a2000000c20200038404006408090006200
  | 1 => 0x188200002144040020880000c510000182200002104000020080000061000010a200000384000040880000c810000192200000084000005080214402008018a400123208010a071000080620042804400c53208018a051001000a20064080400c510080200429003408520084182400850188018a621003200e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3d318149140704528f38734c14b04a2481c3185103080040
  | 5, 1 => 0x8e252172005f79d50245c0c26d46965191d85d654f5053c1
  | 5, 2 => 0x3c10a09eb864781a2a1c3a54183067a039e6365046918503
  | 5, 3 => 0x5f3b00533c7ba0081bc17ae0990ed7140463d006c
  | 6, 0 => 0x3f75355140b43d4df2db25363f65145355025143f4cf2c54
  | 6, 1 => 0x3fae315380b60d4514e35ed4c41538db6eb81f9e78c94e38
  | 6, 2 => 0x1fd534d0fcb4c71531e323f2c41e41f79e141f850ff0fdb4
  | 6, 3 => 0x514f03536d3609453a3f6cbe3f6cb3532536e3c50f536072
  | 6, 4 => 0xc47e743f9c741d4d0fd39ef10ffc54c7fe74538db9c79d36
  | 6, 5 => 0xdf40ff0f15143f8d34e01c42e54
  | 7, 0 => 0x143cf50f50f3cf3cf50f3cf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 195 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 195 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 172 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 172 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (10, 26), (10, 42), (11, 43), (16, 24), (18, 26), (25, 24), (56, 24), (27, 26), (58, 26), (32, 40), (34, 42), (35, 43), (41, 40), (56, 40), (41, 43), (58, 42), (59, 43)]
def r1sG : List Nat := [8, 8, 10, 10, 11, 16, 18, 25, 56, 27, 58, 32, 34, 35, 41, 56, 41, 58, 59]
def r2sG : List Nat := [24, 40, 26, 42, 43, 24, 26, 24, 24, 26, 26, 40, 42, 43, 40, 40, 43, 42, 43]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [11171665745960]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | 4 => 223
  | 5 => 801
  | 6 => 371
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8b551f7c12b9f7a
  | 4, 0 => 0x4ed110e04ec46c794d0765784c8e48c44bfe238f4a74b0b84735657246db10504668c5b5412d45a93f1345043dd361d33c8090443c6480b23a442d5f39b44e7739b32eab399f7540387197e138690d0f37df857d3732f99a3726567936d010eb33bb6f4733a46d463337768d3261b6b0311a1f57308eb27f2fc620d92f4bfbe92f2e217f2dd85dc72a29c043286fd325282552ec2714057c25c8c414225ac5162104244b2099deea1c00587a1b300b53179d2729169a054c1296468c0fb931c50fb3cb000f81d08f0d9691100d834acc0d267d050c5665430bac1cc80a2379f207afcd3a072a6640055aab7c04b6683004987d8d04218d0902ed130d010cbd92
  | 4, 1 => 0x9fc2b2539dd81d399d3182df9cbc64b09ad65e3299975d96992e0413975dc95094f011819448870093885c2291da56ba91b5d240914a2dda9112af7d8fcff8e78f06efcb8a5296c0895b360587c1a94387bfe200876c164686e28272864cc1128296764d81882149805d571b7a1eafc279cdff53791c589f77eedb357535fa5074e929ab73f343ba72c3a83f71ecf02a70a009e37088040e705d4ee46d5138c96864699e67db007265951f60631f570562e115c06295b15561dca06f5e9e6c8a5e7160c35e5a282c5d9418aa5d71087c5d5bb5f45c6116d25c5330e2579c77095754372f561180995394c8d152d9b06c52a630265231b79450656a625046fbac
  | 4, 2 => 0xdd9c99eddb6f013cd99e7e49d91b7842d9102998d7b626c7d665238ad6248939d5d95e53d54b3c49d31cd1e4d0554963d02fb054cfce7b1ccfaa99a5ce8bc486cd1e7e1ecc28021ccb9c332ecb491ba3ca6314bbc9ccaaa0c872a978c6b37f26c69c7db2c66b6443c3d92d6fc31db5a0c319ae53bfdfc738bf4e3aafbee8ee93be0b8419baff974eb9bdbb9db91d0b0fb89fdb6ab776f779b63440e3b4fb2270b3f6eed8b15fb187aed513d0ad2467a5ac82208dac37a691ac08874aaaf4effba9f779f4a9c09a09a8ada410a8878486a6b66b0aa6a45dd9a5543b8aa531b65ea4f934b0a4d6ae7ea47a9fb5a39d900ba337e91fa3158f1ca2c4c699a2bcf98e
  | 4, 3 => 0xffe0fcf2ff99eec8fe8ef870fc95ecd4fb40d679fb16f5fefa1b5a94f74ebd03f63f7be1f452be49f25e53b8f1f758e7efd5fd8dedbc3002ebbbc13deb2566ceea790aa7e8bc7cc9e886f6d7e5432fbfe504b41ce3c5064be39f79a1e2b07affe289c757e241143ae1bb6ef2e1a47e29e139c380dea70ec0de631e12
  | 5, 0 => 0x1b618c1e1b0b83d91ac8d30319f65ff219705956194434e818bacef8186329a7186170d21765ba411758371017575311171044e716e7a7f5164e91991598dc7f159037ec157c362f1505b83e13ed44921253d5d4110c830010ea060d10b6794d107f45e0107f18170fb3cb000f3e1b0d0e8092540df2d9a50dba9dd00d53accb0c8490080bfe03850bac1cc80a84daa70a598b970a5434940a4ea90f09b148c2092e39dc0921c38608edb31d08c3f47b072b324d0658de2f0634c159061686e2053ff4f8038767820317c8370315517402b60a5f02b3c85e029c84bb0264ab250225f000020a051a01cb9be10190d498011cc0a80050006a0032d2e80023559f
  | 5, 1 => 0x335efe3832f551bc32f34f5532c77ce032bfcbca329e8b683221364631ebfe9b31a3119f30d817cc302b69073002d4d02ed5a54f2eb0c8922eaddb4f2dd9eb9f2d7df7062d5cd7af2c570ca22c317a142c0b851c2bf97fc22bc9610a2bc458522bba153d2a63516a2a3a5d152a3477542a0c9cab29de22a229575b3a28f1ab7628ed2db828e935ec286861e2278a8cbb27882bf827175ea525fd7764248e9643247a73c32474733824288def2424962323fd0e6123c678802399835123580c9e22db7584229a73cf21c98ad1210edb5c20c8f27d1fd607a41fcb251c1f2623591ecd4bc31e54090a1e43c5491dc2c0131d76d3481d2cabd61bfb56be1be8b714
  | 5, 2 => 0x4681cc06466ccd2346392725462b7d4e45ba8d1f4586913d44c40fa4448083cf44349e3343a850314357125c4331e9f74281d5cb427ce4fb4273815941bd2c3d417b79e4412c1dad40fa423340758c444014f86d3fe606443f480e323ee4a5c03ec5b8ce3e943c673e9307293e10334d3dc755183d8a7e9e3d61c83a3c092f6f3bbede623b43a99a3b4174e73b36e4a83b03c5fd3a87fc253a5e0646399f754039665497392fdef539209e7238c5ded538239e013770cafc376fd858375a183836fb267136f966253637ac8935f56ada35d7cd4835c9f92d35c047b235317b0934b85e5534a1b4ce343fded43434be153428392033bc0080339b3ebe338667e6
  | 5, 3 => 0x571d3c715663798c562e41bb55a349d9557b4e5a54c46c54544dc02953d6f7f4539f7fe253617b6d535d1e7952f21bb651bef8ad517fd1865162b1ea5134fa4e510ab3e8510a6f8f50c12a9d50ae9799508e7f2f5034b3544fce58684fc84e9f4fa50eaf4f64d5e84f6356314f4e51d14f228d334f1e95674ec4269c4e528bc94e04ad004de777ad4dd6ab9e4d4827ef4d0765784cd1334f4c7cae544bc931194b70138b4b316cec4b0e88284af7c9794ae701504acf28f34abfc6e64ab779ef4a9eb6684a817ae04a7a9e0549dda64349d2c3bb490434eb4829863547d4600c47d0293a47a7cf0c478c24514788fba146db105046c5bcb4469cfc0446843dbd
  | 5, 4 => 0x6b3e2fe96a63e08d6a1c970c69b236da69a2abab6922e00068eb110f68a4bde068a239f868876cac686cd28f683a1d5e67fe672b67db00726744bc0b670c46a4670125ba66ba01f8663ac29865ba1af965b6232d64e151f564b71dab64049ee363bfde196374acdc635f846d62834fb46161ea5b61466e30610fc96b60e7b704606b6ce06018f0c66003bd3c5fd197cc5f9bb4125f3fff1a5eca9ec95e58fd7c5e51666f5e4d6ea35e3585e75de3f0375d722aa55d08a05e5cfaedf45cdbcc015afaa1bf5aedbdd05aa426d05a7302985a29449c5a1197a759c4d57b59b7eb29599dcdbd596b085d58e68e0658de645858d3eae358ca1f7458b1f4e658876475
  | 5, 5 => 0x7ece82187ec1b1fe7e214e5f7debc86d7d1a27127d0d7a9f7cbb39987c9f036f7c729c917c5eaaa37b57b0787b2ad9a77addfdc57acb46db7a576bdf7a19a0277a09e24f7a046c4b798b89d27974436b78d05f0e785b40df7731055c772d2cf076929c747691ff5d766a12cf7639c552763341d875e7b6e275e671337598b5ac757a40aa74f08b4273e40ec8734b89fc730d0031730a829272fbaa7371854b96716c746f7166cc67715fb287715d64c870f7a35970da9bd8709749946ff4e0ec6f7338c46f6b78a96f0c98036ecbae436eca8d4e6e76d6a36e6d359b6e5d17166e4e80516d87d6b86d1a60806cb72b816c631fcc6c34ad646bb594c06b889296
  | 5, 6 => 0x9522cd0194fec05e94fac89294b466e694ac361e94488700932ceb8892faf80692e84da392ba097892218f8591eaaf9a91ea83cf91c6524c91bb6fc491b5d24091715b769113e5438fcc22598f6531548f5122198ee8f0948ee0809b8e0f6f7a8dfec17e8d16bbcd8d01a0958d00c40f8cacbbad8c563bd48c3043728bc1a5578b3fa4ad8ae70f1f8a730b7f8a3baa498a39fe5e89ec7efc8920a8c388695dce87fe5a2d87ecc7e487103efd86dc2e9485f7ae2785d30f028592acfa84c78ee8847aa137846273f5845a18b08443c14c83e9b1a8834eb947830073c381c173278192d85a80ed22dd80d59f668017ee027fe05c9a7fa29d8e7f7fb8ca7f17b768
  | 5, 7 => 0xab43c3e4ab032fffaafeb241aaf4c17caac11702aabde191a9e7fb39a9a217c3a99c1144a87e9a1fa828d88ca80cf89fa7fb1822a7f72056a77bb334a6d9ba6ca6c2d837a68bf84ca66d24eaa66b73d0a63a1278a62efde6a6117117a60df143a5d7fd09a5cc42e6a5c2ec18a577e73da558b22ba503e193a4e399fda49f3e38a4826902a43530a7a3db0f5aa38beb87a329acdfa23afc1aa136a669a134cb8fa0d18c24a0c9f0fba0658d93a062cf40a026c5629fcf81cd9f1dd3f09eb01e0e9eabc11a9e9636349db9a0939cbbc73a9cb7cf6e9c479ef99c2104699bd3a5ba99adaf0099836d2798efb2e2968af21595ed5909958dacc6954e7d369545ce88
  | 5, 8 => 0xbe4e9ecabe1ab3f8be0373e4bd7551dabcc43b7dbcc05190bc986908bc82b7debc6f8acfbc4645fabbe9a0f7bbe54403bbbceac3bb9b6f59bb74e8d7bb46e775baf32e9bba506588b9ae21fab937cce5b8743f01b864a414b862e092b7eb7bbbb7dd73d4b7a6baf1b74de21ab742ff92b731886bb6c9e2deb6a6fe1ab5f869f8b54893afb5271f1cb523be7cb50b8a3fb45217adb44b2385b432bacfb3c648bfb3c54497b3b99276b39e40c9b3733134b326dbf2b2935eacb2394e0ab1ac75d2b1591820b0e84acdb0e3cd33b0ae4741b0888602b0153d82afce638caf9b47faaef4f2adaedd94b7aec69343adf15047ad34ee19abf23783aba36134ab47cb31
  | 5, 9 => 0xd17469e9d13411bcd0fd6e99d0163189cfcce195cfa8bb51cf429dbecef8eb06ce71409bce3e48b7ce368324ce097f4bcd938a26cd6d4550cd430eaccd382228cd12c0d5cc46632bcbef2acccbef1bdccbc98f32cb7ee249ca6b29cbca3f5756ca319b63ca1bd3b5c9e5e495c9e58483c9ce93bac99da8dac98aea9ac963d911c895c246c81479e6c7b0c6aec7790d20c6d5942dc649a212c58fb670c4d674f7c4034cd6c3e78a11c3a7e7a1c37edd69c331efb3c328cefdc2b16a26c28dc01ec217b8cdc1e61867c1be604dc1b308e7c1949220c16eb390c1458dd3c1030fccc0ccab5ac04ea3f9bfe03c58bfddce8dbfc65702bfb7ce64bf00066ebe8f391b
  | 5, 10 => 0xe3b2ff31e3ac8f3de3410b8fe33e5bc2e3214df4e3192a88e312894de2b39772e2aa33d0e296daf9e2457025e241143ae2370b08e22f5465e22a754fe20e8e02e1d96adae0f5d2d2df1a24e7df0c727ddea2f884de99e175de98400dde20db36de0521c3dcff4259dce17dcedc7cd3dadc3fe1e6dc3bea1adc313309db963c66db8fe4d5db5f52d2daefe8e1da886949da216e78d9eef1f1d97fc8e3d91b7842d8b36e4fd874fe15d800131ed7d33865d78cd2e3d7626b12d74e0ab2d7205751d7191417d6d19c9dd65f44b2d65be9fdd64883d1d5e64593d5e303f2d59a1d41d481850ad3bbe1d6d357df56d33081cdd2d3d01bd2b54f84d2169a8cd17fadfb
  | 5, 11 => 0xf51a150cf4d6245ef4b868fcf4a8dc1cf4807ad4f3d63259f396d01ff3713710f302e8d1f2ec2061f2b19b2cf29d1b9af24d8f83f1d0a742f0dd32ccf0867fb7f06004daf0415244f0118495efde8ff4ef90201fef8c025aef547bd1ee65425eede35c63ed8829d9ed84c10ded52929fed4fb472ed07e5c6ece23e3aecc8aa08ecc1ed22ecb908c5ebbbc13debb43034eb76522feb17289eeae014beea790aa7ea6e185aea3c5908e97dba26e97c1da2e936d323e8cc95d0e80b1283e806720fe7cb9f82e720d8c0e6d98c86e6c8c43ee65c2ad1e6407747e5f13f96e5ed2ddfe5a24c9ce51f2f84e519743be4fac21be4f65917e4c00265e494d43de4293e0f
  | 5, 12 => 0xfffd4cf6ffe0fcf2fef430abfec41addfeb087f8fe84211afe375060fddc6c82fdd81bd5fd93345cfd911905fd82ee1cfd55b6ccfd4cf349fcddec59fc84bba5fc143d86fa72d524f9d48034f9614b17f94df060f923814bf8cc793cf8c512bcf8b869adf7e34756f7e25441f73cc369f6d09d17f630f00ff5d9fc50f5ad605df52fcdd3
  | 6, 0 => 0x2d2ec19c2ce36e242cc6a8922cc19fda2c72e1272c4877812b7939922b11d46e2adb6a2a2956333e293946c1278a8cbb2783d7b8270ebb512571bac0247a73c323e5bb862397bb572360fa3922b211b621c98ad1214ab4031f67255c1f65d2121ec0079b1c69f4651c311d641bc5544f1bad76361a8e1e561a6da0de19b8168017575311170178b316e9dcd916d7f0e015ba0beb15862d3b14fef9e014ecd21f128d66fb11f3f23f104786800fd568ce0fa9eb3b0dba9dd00ac489600a625f7c093102920921c386082879d506b4a15706a72c5f0620e99a05ecd5a403f6909003b10fe60387678202ba013b02b60a5f026b632d021a083000e4e489008d3f38
  | 6, 1 => 0x55c1b3dc545ec2f553660379527dd6fc52700081523241d651be7225519c681a518fca975096e820500516034fe008f64fc16e244ee98b7b4e04ad004d0b67864c33872a4c2eb4744c2c264e4c0bcfb04b7aca9c4a002b7b49dda64349d2c3bb4926cdbd482dd2cd476a14ab4638bc0344c40fa444ac6056444d4f884446364143e5a6ea4370c8e142ce3c6142ab3da9416d58e0400634443fc300563f6479383ea163cb3cee81e53c342c303aa69dd83a86e47f396d0f6e386e1284385ec8e5380242eb378eeb79378253863734f411362c809035317b093483af6e339a291c32f551bc3221364631b0089231a80ded2fd1e49d2fab22d72f4793972da41d8f
  | 6, 2 => 0x8114018c7f95e64c7f60166a7db7c2577c729c917bc6974c78f12a1a778f46e57753fbaf774fc68e7713062575d0cfb8752bb62674bf188e7493c4e07407ca1a734caeea730a8292726413ef71f4eae17010d4096ecbae436eaf9cda6e74fb2e6dc3019c6dbcc28b6daaec266cf1a4796cb2dc486c842e416bb594c06b3e2fe96a1c970c696d0a13691564c268b6b4d468420393670c46a46655fe5465de997d6471f46461acb03861422f3f610104c4608556705fc7e6515f5742815f4ab62b5edd3ff35e9428605e63dae35e51666f5d38c3005d0e41fb5cfaedf45cf4d2525ccf1b7f5b25c0045921b8ea58f1d0035830328957dd6d6856fd873c56132c01
  | 6, 3 => 0xb99e7f7ab960281ab91b6750b8ac1506b840471ab7d2d0e2b76cb34fb6b45a4cb62466a4b5238496b49b8851b3a8f7dab0e3cd33b0b5f857b0895a51af39fffdadf15047ac2d6267ac119fa2ab5661eba9e7fb39a828d88ca576a76fa4705b8ba3f04d9fa2c94220a162d51ba01711039db9a0939d44e68199c1bf93985a0a27968af44e961dd6119545ce88949eeb8494488700942a331093cd76c592e607d592590b099113e5438f97c61e8ee8f0948e3b86a88e21680c8be91fc38b8e71108a730b7f8a001e73895ee1208902944a88fba1b58850daf3883e11d2883d24868747e9818715e09a87103efd85c4d670855760388471b48a832a31cd812576f3
  | 6, 4 => 0xe1ae5990e17805f1df9b2bafdf958795de2e8696ddc13115dd36efa1dd2e7a91dc3fe1e6dc3bea1adc3b20a1dc02bcbcdb2cfe62daf47542da90f8f0da23181fd8fc914cd8ba77a3d88a1a6bd82603d4d6e04b7ad6dc53aed5fe7452d57ca830d579ca03d50c53cbd4ec02b3d3d117a3d0c36bd4d0b1d339cfb2f516ce1d5439ce10085dcdf7ec3ecd938a26ccbee9cecc7c29d1cb4886e5cb3c9edeca6b29cbc97e0056c91fe863c90664f8c84a408cc7c13f32c59e75ecc50b935fc45b489ac4261685c3c051f7c2e35fefc1a9de74c1458dd3c0d9d623c0b515ecbffd4df6bf660ad7befbb22ebedfc812bd59f062bd4cc0b8bbf07623bbe5f767bb78fa15
  | 6, 5 => 0xff8168a2ff7f26a1ff3497e8fef79a7bfe84211afe78a72afd82032dfd5673f3fd1d9b12fb19a5fafb02aea3fab971d8faa9b50ffa4b37e8f9d48034f9248aaef845e756f62d155bf6194ea3f5abd86bf54a1ea3f461d4dff3d63259f33df63bf0dd32ccef6113a7ef5547deeec460d1ee82f3c0ee6432c6ee56ea99ecbc01e4ecb908c5ebd3d567ebb17d13eb76522feaddddefeac8395de9f5b172e80b1283e6f491ece6ea7567e66165f1e63fe7e1e5f13f96e5ece2a2e527ab90e4fac21be3a77b58e2496314e1f31a5a
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdabd96f6cf7e460ec7c13f32b5f0be62a967b5099d544d89987c99cd9545ce889374a8b29113e54381e50c077d6da2187c729c9178f12a1a771306257407ca1a6ecbae436cb2dc485bafac8c56eb0cc34638bc03104786800f0260ba
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c0c0c0f000000f000f0000000000f0000000f000000303030300000000f0f000f000f0f0fc0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0000f000f000000
  | 0, 1 => 0x5000500050005000000f0000000f00f0f000000000000f000f000f000000c0c0c0c00000000f0f00000f000000c000c0000000000f0f00000f0f0000
  | 0, 2 => 0xc0f0c0f0c0f0c0ff000c000f000c00f0f0c0c0f000c00c0c0c000c0c0c00a0f0a0f0a0f0a0ff0a0c080f0a0c08808080808080808f0f0f0f00000000
  | 0, 3 => 0x80f080f080f080ff0f0f0f000f000f300030000000000f0f000f0f0f000fa0f0a0a0a0f0a0af0f0c0c0f0f0c0c505050505050505f0f0a0a0a0a0a0a
  | 0, 4 => 0xf0c0c0c0f0c0c0c303030303030303a000a000a000a0000f0f0f000f0f0ff0f0f0f0f0f00000000f000f000f00c000c000c000c00f0f000f0f0f0000
  | 0, 5 => 0xf0a00000f0a0000f0000000000000000f000f0f0f0f0f000030300000303f0f0f0000000000a0a0a000a0a0a00f000c000f00000000f0f00000f0f00
  | 0, 6 => 0xf0f0f0f0f0000f0f0f0f0000f0f0c0c00000000f0f0f0c0000000080c080c080c080cf0f000000000f0ff000f000f000f00c0c0c0c0f0f0f0f
  | 0, 7 => 0xf0f0c0c0c0c0c0cf0c0c0c0c0c0c0cf0f0f00000f00000000f0f0f0f0f0fc000c000f000f000000f0f00000f0fa000a000a000000a0a0a0a0a000a00
  | 0, 8 => 0xc0c0c000c0c0000f0f0f000f000000c0c0c0c0c000c00f0f0c0c0f0c0c0c00000000f0f0f0fc0f0c0f000f000ff0a0f0a00000000a0a0a000a0a0000
  | 0, 9 => 0xf0a0a0a0a0a0a0ad0c0d0c0d0c0d0cf0f00000f0a0000c000c000c000000c0f0c0f0f0f0f0ff0808080f080808a0a0a0a0a0f0a0ff0f000f000f000f
  | 0, 10 => 0xc0c00000c0c00000000f000f000050f0f00050f0ff0f0c000f0f0000505050505000500f0f00000a0a000000f030f000f030fd0c0d0c00000000
  | 0, 11 => 0xf000c0000000000f0e0c0c0f0e0c0cf0f0f0f000f0000f000f00000f000f003030300030303f0f0c0f0f0f0c0f00c0c0c000c0c0cf0f0c000f0f0c00
  | 0, 12 => 0xc0c0c0c0c0c0000f0f000f0f000000a0a0a0a0a0a0000f0f08080f0f0808c0c0c0c0c000000f0c0c0c00000000c0c0c0c000c000cf000f000f000c00
  | 0, 13 => 0xf0f0c0c0f0f000000f000f0f000f00c0c0c00000000000000f0f000f0f0ff0c0f0c00000000f00000f0f00000ff0008000f000800a0a0a0a0a000000
  | 0, 14 => 0xf0f0a0a0f0f0a0af0f00000c0c0000c0c0c0c0c0f0c0ff0f0f000f0f0f00c000c0c0c000c0c00f000f000f000f30003000300030000f000f000f0f0f
  | 0, 15 => 0xf0f0f000f0f0000f0f0f0f0a0a0a0a00003030f0f0f0f0000000000f000ff0000000f0f0000505050505050000f0f0f0f0f000f00f000a000a000a00
  | 1, 0 => 0xf0000000ff0f0f0f0c0c0c0cf0f0f000f0a0f00c0d0c0d0c0d0c0df0f0c0000000000000030300000000c0c080808080808a000a000a0a0a0a
  | 1, 1 => 0xa0f0a0f0a0a0a0af000f0f0f000f0fc0c0c0c00000c0cf000f0f00000000f0f0f0f0f0a0f0af0f0f000f000f00f0c0f0c0f0c0f0c00f0000000f0000
  | 1, 2 => 0xf000f000ff0f00000f0f000ff0f00030f0f000380808080f0f0f0ff000f000f0f0f0ff0f0f0f0000000ff000c000c000c00f0f0f0f0f000000
  | 1, 3 => 0xf0c0f0c0c0c0c0cc0c0c0c0d0d0d0dc0c0c0c0f0f0c0c00f000f00000000c0c0c0c0f0c0f0c505050005050500a0a0a0a0a0a0f0ff0f0f0f00050005
  | 1, 4 => 0xf0a0f0a0f0a0f0af0f0f0f0f0f0c0cc0f0c0f00000000f0f0c0c0a0a0808c0f0c0f0c0c0c0cf0f00050f0f0005f000f000c000c00303030303030000
  | 1, 5 => 0x500050f0f0f0fc0f0c0c0c0f0c0c000030303030303f0f0c0c0e0e0c0c303030303000300f0f00000f0c00000000f0f00000f00f0a0f0a0a0a0a0a
  | 1, 6 => 0x70700000707f0f0f0c0f0f0f0c000050505050505a0a0a000a000a00f0f0a0a00000000f0f0c0c0f0f0f0ff000a000f000a0000300030f0f0f0f
  | 1, 7 => 0x303030003030300f0f080800000000c000c000f0f0f0fc0c0c000c000c00f0c00000f0c0000f0f0a000a000a00f0a0a0a0f0a0a0a000030f0000030f
  | 1, 8 => 0x30300000f0fa0b0a0b0a0b0a0bf0f0e0e0a0a0a0a005000500050005f0f0f0f00030003c000c000c0c0c0cf0f0c000c000c00c0c0d0d0c0c0d0d
  | 1, 9 => 0xf000f000f0000f0f03030f0f000000000000f0a0f0a00003000000030000000000f0f0f00c0c0c0f0c0c0c0ff0f080808080808f0f03000f0f0300
  | 1, 10 => 0xc0000000c000030f0f00030f0f0000f0a00000f0af000f000a000a00a000a0a0a000a0af0f0f0f00000f0f0000f0f00000000a0a0a0f0a0a0a0f
  | 1, 11 => 0xf0f0000f000f000f000a00f0f0f0a00000000c0c0c0c0c0c0f0f00000000f0c0f0c0000f0c00000f0c000000000000f0ff000f000f000f0f
  | 1, 12 => 0xf0f0f0a0f0f0f0aa0a0f0f0a0a0f0ff0f0f0f0f0c0f0cf0f0f0f0f0f0f00a0a0a0a0f0f0f0ff0f0e0e0f0f0e0e000000003030303f0f00000f0f0f0f
  | 1, 13 => 0x3000300030003000000005050505c0c0f0f0c0c0f0ff0f0f0f0f0f0a0a000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3020130201003
  | 4, 0, 0 => 0x1e1c020140605011d4101c021b41a0605194180d0c0240605170140806160141508060141008141340812060140a060111410020f0e40d0c0b0140a0609014080706014060501044
  | 4, 0, 1 => 0x605012c42b05022a42706052540629050141002012842706012440601262440605140140602252441a08060f42302012240d0c210141e20020140806011f4101c13114180605024
  | 4, 0, 2 => 0x3102013640a06020142705012d42b050126435080c0143408160140501262d4101c133343231020142b05022540605300140502252d41a2f060142b02012440c2e020140201242d4
  | 4, 0, 3 => 0x3e06050141020021341a0605014080613264060b012441a0d0c0143d0802014101c021340c02013c408063b01406050239406020f3a40d0c023940605023840502013742b2705014
  | 4, 0, 4 => 0x100816134080642014101c011f40d0c01114050b012d41e1c012640841160141e1c022542b08021340802132d40806162543f0605014101c160140d0c021940605024043f0d0c014
  | 4, 0, 5 => 0x605470140521012d408060b134460d020140a0645014100521134070605014060502134440a060140806020f41e02010e42b08160140821134340621012440816012d42b050b014
  | 4, 0, 6 => 0x4d060201406054c0140806211341e1c170140d0c4c01406054b014084a060140a06012641e1c0b0140a06022540806024942348020142b05140140616050140806171342b0521014
  | 4, 0, 7 => 0x8060151418080c0240831500f41002130e44f06050240602192441e1c21014083b012d41a0605254060502014101c132641a06012440d0c0201408064e0f42b0a020140a02012d4
  | 4, 0, 8 => 0x605015743506050141c02015641016010e40602015541c0213434101c420145406050141e08211340601112442b1a050140609012441a05012d4080602534520c02014270605194
  | 4, 0, 9 => 0x8020f2d4080629014101c0b134085c020141a08061342b05011140501112d40509012d40605015b41e5a1c014101c020f40605015940a060b0142b05021941058081340502192d4
  | 4, 0, 10 => 0x1c06021340806161940806131140605450140806091343508600141e1a1c0145806050140806021b41008160f4065f050145e2f060140a06210145d1c020142b08020f4101c17134
  | 4, 0, 11 => 0x54b012d41e1c011140d0c022540602012441021133a46406050140605022a40605630140602133a40605020f4620605014101c211341e1c021942b2f020141e1c610142f02012d4
  | 4, 0, 12 => 0x86b160140502012d41e1c02134105a1c134060567014106a020140806690140605026840d0c670141066020142706050140a06023840616013a40605026540d0c026540d0c01264
  | 4, 0, 13 => 0x80602134101a1c13402010e5640605017140d02017046f06050140a06021940802016e42b056d0144a06050141a0a060140601245940806133340602016c42b0502014
  | 5, 0, 0 => 0x3102193a43579080602015001008211341008317802531060502015770605020151a083101565101a76310151008314b015083106010450806050b0151008317501510740514015103173013a51e1c02017250d310c02015
  | 5, 0, 1 => 0x101808027251e0802137250008061601410310514015083102195651e1c0802015101a08197250831012c43510310225245100817017251e0201723a5101a08310f50006050b014080602017c5317b0201435100831027a5
  | 5, 0, 2 => 0x10084f31025103f0831255100831017d51018083121510273105255100a060201510775231025180831060253101113a435083106011d5001e1c02014102731012451a083106195103101262450831300143508310617015
  | 5, 0, 3 => 0x10310530015230d310b01510180831815083102804357f060502015101a2f310157e0605020150806052101510740a02015105831013a5103105012c508060201725101a1c0172508310238435790a060201508310111565
  | 5, 0, 4 => 0x101a081372586060502015100a310201531020124435108508020153102013a565101a01723a510081401725101c02197251e31050201510083184015000605210141008273119510830831015103145013a510083101825
  | 5, 0, 5 => 0x101c310126531050126435106431013a51a083101435100219723a51031022a3a51031020f3a51031050238510350831015101a0605015101c3102255310502254351a3106013a51e08310b01523180d3102508310614015
  | 5, 0, 6 => 0x1a086b310153f08310143510088916015100605021957f0d3102015100801722c510741a05015100502010e5310602193a508060201885230d020172527310501435101c0111725100502018751008313b0151e083117015
  | 5, 0, 7 => 0x83102252d51e080201725102731013a5100111723a5105a0801725108a0801265103102010e5103102653a5230d31210151008021b725083106012c5100830017252b0831022a5100831015b51a060502015108a0802255
  | 5, 0, 8 => 0x103e3105015310601113a510060509015103167013a5100813117258c3102013a5310609013a5101a3105015100831132652b083102255080a06020150831063001510310b01245101c02130158b08060201510740502195
  | 5, 0, 9 => 0x1008311625510318d013a50831020137589060502015103f3105015790806450151e083121015000a06020142b083101265100802387250806020156508022572435083101262d510060501115412f3102015101c0213725
  | 5, 0, 10 => 0x101c0802135060502012459208310201574080201565100213723a510083191015100806020f590060502015107405011151008028f7251008315f015108e02010e51044083101508012672435083106023851c310201435
  | 5, 0, 11 => 0x10080c012651005022572523312e02015100831029958a080201435980831020153102013a435101a0860015100802019751096310201510020124725101a180831510953102015083101944359305020143510080c02255
  | 5, 0, 12 => 0x3106050225579101c02015100831029a508310201565101a0801725103f1808315060502012d5083102134351031010e5751a080605015100831171953106020124500101c0213410080c02655107408020f510083142015
  | 5, 0, 13 => 0x1a0831060151008319e01510086231015103101713a5001a060501408319d0143510270501725106f31013a57908060225510050126725100502019c51008319b0151048080201510080c67015103121012456b3102013a5
  | 5, 0, 14 => 0x1008610172510081725725742b05020152731060501510440a3101579080601265083e3106015102f0602015103f0801725080605021953106050126510083101a05101c310b01531050b014359f06050201523350831015
  | 5, 0, 15 => 0x10742f02015100831a301510180831115083130254351031050213500060502194101c31170153f08310601508311601435108a05020154131050201510a23102015103101043a5900d31020150831060240510a10502015
  | 5, 1, 0 => 0x792b08020151008310b1350806050111531013a574352b3105020151008133372510085e31015790802012d5080c020143508060509015310502012d5100831a5015108a080b015100a314501510a4083101510073105015
  | 5, 1, 1 => 0x101831023a51008311713500060501114088c31020152b08310b015080602257250006050901408310b012d5101c020172505020172435101a31193a5101ca702015a6350831015103117013a510082731015233102013c5
  | 5, 1, 2 => 0x10aa3102015233f0d3101510200201725101c312101531052101435060502013a510310201a9508060126725080b0172435a8060502015100802017051c310602015108a1808025103116050155d083102015231a0d31015
  | 5, 1, 3 => 0x310602013a5100831192c510080213725100a31022551e1a0831015100d0c0201508170172435230d310219510ac083101510083102495a72f060201510083101ab508410201725000806020f4100c0502015100201723a5
  | 5, 1, 4 => 0x1a083125435108a082101510084a31015083102014352b080201725100a3101265100831301952b08a702015083106021350802012d72508a702012d510080c0b015103508312558a0806020151006050201510083101ad5
  | 5, 1, 5 => 0x1008a716015083121012d5230d310111508310201b05103114013a510740502015082f06020151008312113508310201af510050b017251e083102195101c0201885790605020151e083161015100201240e51008ae01725
  | 5, 1, 6 => 0x103102250e5101a3101245341a08310151008314e0f57eb30831025002f0602014104d31020158e0602013a510b20831015100517017257908060b0150806b1020152b08312101510081601725083106470153106050b015
  | 5, 1, 7 => 0x103101260e510083101b751e1c3102015105a1c31015101a310525510b608160151001723a5751e0831011151031050201510083102b55108a0802b45310530014351e0802257252b0831140150821017243508310616015
  | 5, 1, 8 => 0x831015743510083101b85a706050201535083101435103130013a510080c21015104f3105025103102192450a3102014353106013a5751008011f725080c06020151031013a2c51e0801267251e0802019c5238a0d02015
  | 5, 1, 9 => 0x100831025351027310519510180831025100831011d508060b017251e08310213508313b014350831064b0151005210172510083101515100831170151e3102013a510ba083102508319b0156508b9060201506050201725
  | 5, 1, 10 => 0x3101263a4351008020172508300172435080617017250802012d5650806050201510310201555103f08311951027bb31015103102383a579080621015103101112453102253a435080d0c020153106052101510086002015
  | 5, 1, 11 => 0x10083101bf5101a1c310151a31050143510be0831015100a310b01500060502014107f0502015230d0c02015100831bd015108a08bc01510310501575103531050153102010e43508310225565101a0825725000d0c02014
  | 5, 1, 12 => 0x1a084131015c3083102015101a31013a5101c31021953105021943506052e02015103105015b5084f31060250831c20143510c10831015100831c0015083101265651a083106255230605020151031050159508310602015
  | 5, 1, 13 => 0x108a3f080151a0831012d5100a0201725103f31013a51008312901510c51a0831558083101435088e060201508062101725101a08311351e050201725791002010e51e080602015bb31020143508060201c45108a1a08015
  | 5, 1, 14 => 0x1008017257510350801725108a080219510317b02015101c0225725540831060151a08061601510083101c751e080b01725083145014356bbb31020152b1a083101510083102c6510310b010e51008273125510080c02395
  | 5, 1, 15 => 0x100a31210151e081701725101c01267250831060157508319b0143535083106015100831012c510c908310151a08017243510c80831015230d31020150a310602015101c3101115310501114351e7408020157e080c02015
  | 5, 2, 0 => 0x80219724350831022a4351e083102015105a083101510060201245089302015650831020f435100831ca015100225723a510583105015100831021b5100831300152b083102195083102192d579080602385105e2f31015
  | 5, 2, 1 => 0x101c3102135107405022a510083101cc508310201cb51008311619523180831025100201720e51008311311510a702010e5100126723a51006050225510310545015310602253a5101a080c01564083101435108a0801115
  | 5, 2, 2 => 0x1074050225510080c0219510270605015235231020152b083101115310602010e510060501265310601263a510740201245310b013a43531050201565101a0501725083101112d510081326725100802139c5083109012d5
  | 5, 2, 3 => 0x103105630151c020172435103102133a5103105020f50827310143508310b0156508011172435100831028f51e082101725791a0806015108a02013a5413102013a508310265435103121010e51a31060501510623105015
  | 5, 2, 4 => 0x10bb0201725100502012d510640d3101510080201cf510ce08310153102012d3a51031020124510742705015340831020152f3102014351064310501508310201cd5083167014351074050126510050219725103105022a5
  | 5, 2, 5 => 0x100842017251008450172558083106015d2310201d150201723a435bb31060201510080c011150831065f01579080602195270605020158a2b08020151058080172531060502195102b05020152b3102013a510083102d05
  | 5, 2, 6 => 0x10d4050201508310645015080201725651008316901510310502685060502014351027310501510050111725103102d33a57f312e0201508021372435100a3102385103116013a51008171972510083e3101510310502655
  | 5, 2, 7 => 0x90080602015101c0b0172510310201d651a080601725100c02013a51a08a7060157908060111510083117255310605011153121013a4350831301943579080609015103f08310151031056701510310201d5531060509015
  | 5, 2, 8 => 0x831017143508060502255101c1701725b2083101435083106020f5103102016c5101c05020156f0831014351064080172508060201245083121015651008022a725740502014351031010ed751008020f7257e350831015
  | 5, 2, 9 => 0x8310104435863508310151008a501725101a0a3101510310124595100b01723a5790602013a500060201244640831060151008a301725100831133350806021972510050213725083106022a51008060213510180831265
  | 5, 2, 10 => 0x806090172500060501264101701723a5100827017251074080213508314b012d51006050b01531060b013a51008026572510080b1372508270605015104a3105015101c3102015310502014350006050225408060501265
  | 5, 2, 11 => 0x3130013a4351008d802015106f3105015082731060155d08020172510080616015080601117251008310194510930502015102f0201725100a310219500270605014083106026556b3105020151008171372510086701725
  | 5, 2, 12 => 0x101c21017251e101c02015083117014352f3106020152b08050201508310667015108a08020151074050b015101a31253a5106f0d31015080502012d5103102013a510350831195103105017151c06020172510203102015
  | 5, 2, 13 => 0x80602130152b083102015002b05020141e1a0801725083102012d510080731015101a31010e5000502012d410740816015180831024350d310201d9510c508310251031050104508313001565100831021351a083119435
  | 5, 2, 14 => 0x8060213725100831dc015230d310225510080c4c01590312e0201508310201db51008123101510310201da5100831ae0150c060502015100a310111508061602015060201723a51008319d015a70602013a510080201225
  | 5, 2, 15 => 0x230d3102655230d3101265310621013a5dd0831020151031051701510083116015100821137251e080219725b90605020151e0861017250831bd01435103102190e510150831015100831252c508020172435102101723a5
  | 5, 3, 0 => 0x103531013a510080c020151008017172574060502015230d31670151e083102255101abb31015108a0a0201510183105025106f08017252b08316d015086b02017251008de0201510083130255101a310519510060521015
  | 5, 3, 1 => 0x8060213410c53508315100831011f51e080111725100502017250d060502015103101110e510080104725083106017151e0831012651a31013a435101808310b5e0310201df508311401435107405210156f083106015
  | 5, 3, 2 => 0x105a1c01725
  | 6, 0, 0 => 0x1a083102014360010081701725000831060b015100831021943610b6083102016103508310201600103105210150010080b0172577083106020160079080602015103102013a0e6003106050201510080d312101610740831140167e103105020161008310521016
  | 6, 0, 1 => 0x80602017251008312e020160008a70602015101a31050201608893102014367e100802017267e107708310260831020143df61008310201886100831011143623100831020161008310201e1600101a0831255000831300143586103105020161e10080201726
  | 6, 0, 2 => 0x10e21a083101686083106020161089310502016791008314501600100a31020151008310201566a6100831020168610080201726000831062101510080a3102016103102013a4368b1008310201608896b310201600100821017257f083106020167e08310602016
  | 6, 0, 3 => 0x100831060219600103102253a510741a083101610083102010e6e41008310201610083101263a6101a080201726083102e3014361008310201876103105020124610e0083102016001a08310143510083102253a69010310502016101a0831060160010350831015
  | 6, 0, 4 => 0x10088902017261008310502196103f080d310161008310609016101a77083101600101a310501510740831021967910083102256001e08020172500103102010e5101a080d3101600103101263a5101a0831050161a08310602016000831021943510083102013c6
  | 6, 0, 5 => 0xe5100831020160893310201436100831050111610310602013a600105808310150010bb31020151074083101116083102013a4361008273102016001031050219508893106020161008bb3102016000831011143510080d310219610083106011167910083101266
  | 6, 0, 6 => 0x7e101a0831016100831012672610086b310201610083102019c6790831020143610743102013a6000831020156500101a080172508310602012d6001031050111510083102257261008310201436003102013a43510080d3101116101a0831012c61008763102016
  | 6, 0, 7 => 0x8310602195108a08310201610773102013a61008310b013a60010640831015100831a102016742b0831020161008310201d96001008021972510a72f310201600100831020f5108a080d02016089f310602016100d3102013a6001a08310601510310502013a6
  | 6, 0, 8 => 0x8a7310201436791008310b016100831b10201600101c02017252310083102656103102e6013a600100827310152310083101266001008011172510082f31020167910310502016101c08020172623100831022560010310b013a5100802130172686101a0831016
  | 6, 0, 9 => 0x100802137257e103102013a610083121013a610083117020161008310c0201600100201723a5100806050201608310602013a608a831060201610080201723a62310083167016000831060111500102f31020150008310609015108e3102013a60831020172436
  | 6, 0, 10 => 0x86103102013a600107405020151008310b01726790831060201623083102014360008310201435101a08893101600103121013a579100802017261008b9310201610740805020161031050201726100831060201610a7310502016001006050201500310602013a5
  | 6, 0, 11 => 0x83102014356623100d3102016101a3102013a623103105020160010310502015001008310104510080d3102016100831170172610180831020160010083101715100831050201600106f0831015791008312101600086b310201510e70831020161074083102016
  | 6, 0, 12 => 0x10180831025100852310201610088e3102016e00831020143610083121017261e100831020161008310201e8600101a08311951008310201c4610083102e60160010083117015083106020172608a73106020161031052e02016231008310b0161008a70201726
  | 6, 0, 13 => 0x2308310602016e910083102016000831060201510080201728860000060502014107f083102016791008310238610083101264362310080201726001008020172510083130020160008060502015101a083116016100831022543610893102013a610083102012c6
  | 6, 0, 14 => 0x100831300157910083102196102731050201610083101113a600100831012c500230d310201500103102193a579101a0831016103102013ad1623080d31020161e0831020172610083102193a600101a31013a50831062e020162310083121016101a0831013a6
  | 6, 0, 15 => 0x901008310201610083106012661008310b0143610b3083102016101a083101726101a08a7310167910083101116000831022543510740831022a61008310201df610083106022561031050201436001e08310201500103101113a5d2103102013a6103f083102016
  | 6, 1, 0 => 0x102b083102016100831050126610083102012d679103102013a6001031020124510080d31022561074083101266100831021972610b61a08310161008310502256101a3508310161008413102016237e083102016107408310225610083102012460008310126435
  | 6, 1, 1 => 0x100831d4020161008310201d1600103f0831015101c310201726083106020143610083102e30161008310111726001027310501510089f3102016001031050126523101a0831016100802017243600101a083101510080d310126610082731050160010310502255
  | 6, 1, 2 => 0x10080225725080d3102014361008310213726a6101a0831016101c083102016083105020143608a7413102016100831160201610310201723a610a73102013a61008310213016740831020143623100831021961031ea02013a6100831210143610080201729c6
  | 6, 1, 3 => 0x8310b01435107431050201610083102013a6100831060b0161008a8310201600100801267257708310201436000831060225500101c310201500310502014351008310201eb6231008310111610b93105020167910080602016d2100831020161031060502016
  | 6, 1, 4 => 0x83102012d510773105020161008170201726100831050b01600100831021351089bb3102016107408310b016100d31050201623103102013a600108a08020150008413102015100831300143600103102013a5100893310201679107408020160008310601265
  | 6, 1, 5 => 0x107408a702016100831013a5761018080d3102600100831160157e0831020143600080201724350831300201436001031050b015100806020172610083102017c61008310201ec61008a7060201610770d3102016002b08310201510080d310b0167910083102016
  | 6, 1, 6 => 0x101a083101436001005020172579100a31020161074083121016083106050201686083102014362310080c0201610080d0201726100831ea02016001031013a57574083106020160010080c020151008050201726000831210143510083106210161074080201726
  | 6, 1, 7 => 0x10083102017261077080201726080d310602016
  | 7, 0, 0 => 0x83106020157e100831020160010080201725001008310b0151077083102016001031050201510080d3102016100831050201610740831020160008310201435100831060201600100831012650010083102255100831020143623100831020160010083102015
  | 7, 0, 1 => 0x10083102017261008a73102016791008310201600103102013a510083102013a60010083101115001008310219500101a08310151008893102016101a08310201686100831020160010083121015
  | 8, 0, 0 => 0x10083102015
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
  | 0, 0 => 0xd6f01f140343c01c900d7aff8d972b14814280
  | 0, 1 => 0x50a1e5007f42807c780c6801a1e030200687e0
  | 0, 2 => 0xc7cf9a1e735bce6065caf5e1a9e7211087fd00
  | 0, 3 => 0x874e1ff580e0806bfe0ac5e1adff14eb7fe790
  | 0, 4 => 0xd6fb87268ea1481787ffffc050a7f030e6bfe0
  | 0, 5 => 0xd0f01a14001d7f94803f8a0150a4343c01407f
  | 0, 6 => 0x75fe5eb835a807f500864a1a147fe3cfe36ff
  | 0, 7 => 0xd6eb9add73e2b017affc0d3e5e07ea14056290
  | 0, 8 => 0xc0c81f1e031b0e6b7dc005ff8f183f28054280
  | 0, 9 => 0xfcf21add7f43c060600c7dffa9e42b1786bd60
  | 0, 10 => 0x603800a7cbc3fe87e053a1fa1e00bc31eb500
  | 0, 11 => 0xd0a01adf73feb07c56029047afff0182e687fc
  | 0, 12 => 0xc6c81afe02b1406a7f0c6c01ad4031a207c79c
  | 0, 13 => 0xd6fc00ea7f02001787ffea01afe0343c856280
  | 0, 14 => 0xfcfe1a1d031b3e7c7ffc6c380e180e0c18387f
  | 0, 15 => 0xf8fc1ffe40a57f80060d0fc0a7583ffcffc790
  | 1, 0 => 0x7001ffd73e3cfe3e7cd0a0052003130854290
  | 1, 1 => 0xaf521ffe7f1a0e7fd00fff3ff1e7ffbef80060
  | 1, 2 => 0x70c1a1f8347f0422fff8fffff403438e7ff80
  | 1, 3 => 0xfeeb98d9ff1b7e03800c6dbea15beb14fffd60
  | 1, 4 => 0xfcf3fffff31e006b790c7cb9a7f83e38e1c9a0
  | 1, 5 => 0x35ff8d9f0a451eb7dc39307a1f00bc0ffe790
  | 1, 6 => 0x2b01ffdffc0c37d4290fca01adfffe3c800aff
  | 1, 7 => 0x38347a9403037fe061cd0f81f1e43f3c817803
  | 1, 8 => 0x2903f5aac3fbc801860ffa4181973438e63e5f
  | 1, 9 => 0x70c1f3f80014f94003005ff8f97353887c7e3
  | 1, 10 => 0x385e0fcb00ffc790ac521ff47cbc0057a90
  | 1, 11 => 0x5c1f1e43f2806365f005be5c07c000ffc79f
  | 1, 12 => 0xfcfff5ea7fffeffffffac5fffdff00051e87ff
  | 1, 13 => 0x820000dfdf97ffff80180f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe6ffbfe06803f28c80200001cd97290087ffff
  | 0, 1 => 0x5bfdffe06800007ffffe603001f97980c007e5
  | 0, 2 => 0xe6cb9cdff79bfef365ca4021cdff690087f81a
  | 0, 3 => 0xa4021fe0686401007e5a4021cdff56ff7d2010
  | 0, 4 => 0xe6ffa3268e90087f81affffffffff9b2e007e5
  | 0, 5 => 0xfca0000003f28c802ff035480439bfeff81a
  | 0, 6 => 0xfcbfffff980c7f81aa402000003fffff37fd
  | 0, 7 => 0xe6cb9cd973fc0d7ffffe6ffbfe06a900852010
  | 0, 8 => 0xe6cb9fffff9b2e737fd00fcbcc063fc0d52010
  | 0, 9 => 0xa4021ffffc03f2f365ce6ffb49fd6900800000
  | 0, 10 => 0xe603001f97fc0d737fd5bfde0000064017f81a
  | 0, 11 => 0xe6031cdff7fc0d7f81a19005cdff7980c737fd
  | 0, 12 => 0xe6cb801f969008527f5e6cb9cc063980c7ffff
  | 0, 13 => 0xe6ffa01f97980c7f81aff03401f9693fad2010
  | 0, 14 => 0xa4fea019139b2e7ffffe6cb80000064d180000
  | 0, 15 => 0xffffffe06867f38000000fcab7fbfffffd2010
  | 1, 0 => 0x1ff97bfffff365ce60303200a900852010
  | 1, 1 => 0xa4021fffff980c7f81affffffffffffff80000
  | 1, 2 => 0x1f9403f2d27f5ffffffe06b9b2e7ffff
  | 1, 3 => 0xffcbdcdff79bfe80000e6ffab7fbe90087f81a
  | 1, 4 => 0xffffffffff980c73018e6cb801f97ff2f0c9a3
  | 1, 5 => 0xfcbcd97064d1f365c1934601f97fc0d7f81a
  | 1, 6 => 0x5b015ffffd6ff7d2010a4021cdff693fa807e5
  | 1, 7 => 0x19347480439bfef365c00fcb4804293fa8c802
  | 1, 8 => 0x1900548043980c00000ff035cd9739b2e7fe5e
  | 1, 9 => 0x33f9c03f28c80200fcbcd97290080cfe7
  | 1, 10 => 0xe6031fe06bfc0d7f81aa4021fe06bfc0d52010
  | 1, 11 => 0xfcbffffffc0d7365c00fcbfe06800007ffff
  | 1, 12 => 0xffffffe06bfffffffffa4febcdff400d0807e5
  | 1, 13 => 0xfcbff97bffffad80a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 237 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 237 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 237 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 237 then wireAt i else 0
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
  | 3 => 1
  | 4 => 88
  | 5 => 464
  | 6 => 277
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4a23f8c8
  | 4, 0 => 0xc0cfa1ccc06567dfc043ece8bfa59f03bd3d708cbb95c2d7b8efd8efb6da3847b5c75ef7b4884c44ac19aa6da7ec6945a6b34ad2a171b82699da18d694a9ccd693485fa292da7e54836c3deb7b130307785b40df76c007246fa9d0ba6f0e568b6e69d42d6c418fad6b11cbb768885e6265ab6c1c650d3fda63dd34f9611e65b260680b2b6003bd3c5eca9ec95ce8a80554c46c5454ba5fa5527c8e0c4f13de5649cf24e149323d1d441fa6ed4416771b42dd58a8410a2d183f9be2623aba68d238d72633366bc452325d183b2cd8472328de7edb2259a2f6207fa2901f46841d1dc2c0131ad8ad0510eb01020fd3f14c072b324d0317c83701d579f200a65609
  | 4, 1 => 0xfd3c0a19fbf4bd4ff16e62e2f1553985ecaa97dbeb3dec2ce15657c6e0f5d2d2e0458ca0de3ea567ddcafeacdc313309dabdabbfd882078ed86500e6d85d3db1d83f4387d53e8856d0464917cdab6c72cadb1940c7a717a1c5088cb1c2fbaf10
  | 5, 0 => 0x2043cba51fc687291f2501391ec0079b1eb8ad211e95d9e31e00ff0c1df2cc5a1d4b00d31cdb63431cda33801bd5f48d1afcf35a1a8e1e5619861b5e185952bc17a40b4816e9dcd915c7fb381537d5f614b27bb213adea2b13741a2e12ebe5d51108946c10eeeb950fb50d6c0fa9eb3b0f350b180f0260ba0ef002060ec24c770e8c41b80e37648e0e02395c0d0243b10bc16a800b3692f90ac4a3180a83b88709dddbbc09a2140a0970e87a08f8d77208a9b821082879d5080816a1076bba99067edab106799a1205ecd5a4050c707a04e2a7a003f6909003f3e90603cba63e0361a61e0302c296028d0440020147a001e93e3401a39d91015046b400821998
  | 5, 1 => 0x41aa331341a55c84416d58e041272b194098937f407a4eca407a4458407114a040677a1a402e935f400634443e6dafed3e605c3c3cee81e53ce475363c427ca03bb7b05a3a86e47f3a5f78bd39e46177394dc60c3868b4d03858689d37d756e437cbabe237690bda373df3e736ba2bea364cb50c353afde233372295329a2e7431f93a7231a80ded3194120130c6c19f2f4793972ef0e0822dd58eab2d2766122ce36e242c408cac2b0d63ab2a579f092a1fbd482a1210ca2a0105b929ec097d29dbc6632997059929173c0127de415f27aed37625ffd36425a9dd1e24e71b1424b153ae24524c242356ea7e22d609f0217cea18216d248c21013bc42078eecd
  | 5, 2 => 0x64da7c81639728ab633d189862c4581b6278c3776276ca5f623e14e2621bad3a610104c460c3122b60a8933c608556705ffd09795fc7e6515eea1cb55ed288e25e59535b5d9084245d49f7fa5ccf1b7f5bf39d3a5bafac8c5b95fd0c5b794efd5b2886d458cf8def57dd6d685740e1e456eb0cc355c1b3dc55a5bc87559ed19055962a4a54abd7a9546ba53e52a437a852700081518fca975158912451432e67511efd4450de62f350a8cb80501125de500516034ff862104dd581ad4cb8418e4ca6f86a4c170be74c074a8a4bdf3c994acc6c69482dd2cd4703d98f46f4b45a469a83244602f55d45ff56eb4512bd9644f886f04292611842209dfd41dbf6f7
  | 5, 3 => 0x904a863a90167ed69013bde58fede01e8deba1668d57ad758cb3801689cc8826899bcdb7895604e988b31e8f883d248687eee04d8790e3f5871dff6d8689b2bb858edb5985055fa08469857383c36a888330e10382d990a8826f908882042e6781e50c078108e5de7daeae6a7cd3e2677c104a8f7bf4df697bc6974c7b7275337b602fc379e9f5a779a424237990b9f677de614a77bd4eac77b0be2e774fc68e7625c62175d0cfb875205e6474bf188e738b6567730bde117131ddab700b9e136fdd38e46f671bb56f2cf4196eecf4856e74fb2e6dcb86e56c99ffb76c283c9c6ba39dd46b8ae8206b11cbb76985a5ea66be247266a8b3a4654b483964f39de3
  | 5, 4 => 0xb0fbcac8b0b5f857b074976dafd12d32af9679f8af7cd9e4af799cfcae877c75ae6e1705ae672b5dadc72417ad32a242acee45f9ab4b065bab25c4a1a8f885dda8e9b0cda8a0e90ca86e0279a7e5b582a7cfb494a7b0925aa6f5d577a668c7f6a63a26eda576a76fa567861da4b7c788a468d19ca400f9a5a26effaea2549f35a22a3ee4a22469faa119ee80a06415ec9fc619719f58283e9f044dd89e3ec5869e3d16699df174889dcc49169d877d999d7ed6539d149ed09cb261d59c5a82169a815ffc9a58ac8a9a005dd7987c99cd987c2b7895a7145e959286bf948803ac9445a72a9373003292b4e38d92949db791752b19914df98c9100700d90695792
  | 5, 5 => 0xd143909fd03832cfcfab15a9cf7e460ecf74395fcef92f5fced64887ce94717bcd5e1889cc7e0956cbf18a25cbdfaa51cbc53e22cb1f441cca5633a3c9806d57c91fe863c9122339c8a45f29c8228508c7f3e990c7c13f32c772423fc668baf8c4763e69c47275e4c45b489ac401a891c3f8f698c3e5d254c3af4355c3116731c2e7c150c29c48a9c16c6460c08f1677c0875342bfc70d53bf387297bdb97bc1bca7c497bc930a5fbbcb2a9cbb78fa15bb259a63badb6f9fba8549f0ba2d1269b9ed2077b9cd1ebeb8c1ccaab75f4c14b73e619fb71e5a6cb6c4a67fb6b45a4cb65da737b61faeb4b5bb3732b48f7014b2e8df91b2e82829b292bd3ab1a818de
  | 5, 6 => 0xf55bd448f4393a02f36bb1bbf26baa6af223f341f10b2a06f0fdd276f019097feff8b867efa30365ef5547deee39c125ee1eef0feda7df63eaa3bbe7ea5ff299e9ff8f83e9f1708be9c83045e8d1a824e8d06b9ae82eb5e1e7a556d0e7a1c3dbe62e0954e5ece2a2e56dd64de55c07f1e52d3902e4fd4ad9e4be3e0ee48ce88fe42bb489e41ed2e0e3fa9abde2a51315e232fd80e1f31a5ae1ae5990e16bf4a2df3becefdf313b5adec84634de970eb3ddc13115dd2e7a91db297d4cdb0a03aadabd96f6da993657d9987873d9847883d97f4f16d962486ed91be07fd8fc914cd765c22dd677e492d63bcfded5305f29d3c0077ed36801bdd300247cd2c30b95
  | 5, 7 => 0xff9600c4ff6935eafef76155fe3951a1fd71b44cfcf204d7fcea80f1fcdcca39fb64177ffb02c9d3faa9b50ff8c01b92f89ea460f845e756f840a0b2f7fe06dd
  | 6, 0 => 0x396aece338c9eb1636af15f834996d1433a9b2a932e1ee1c30d9886e308138b1305ed37a2f41e18b2efef5dc2eea463f2e201c4a2e0d99a729dfe90329d448a429cf721528d369af28a459e927a96b3426ce869c24b153ae249d61082407673222a642ff213b33882092ca611f5bfea11ceee1c51c4a60561c2d5a561c2b91e01c2883c71afd6b9b1a7060ed1a20a81e19c45e5415c5841215502880134e83c4132414d31227ae8812161f0e1090bc161036f8d60fed498e0fb6f6d10f87332f0f63a6900f0260ba0e6d31dd0e5af45c0e310d2b0e02395c0d6ebd470bbb6049090c821006e7db2b0657c985065753ff031cca1b02cded96029e0a3400667d72
  | 6, 1 => 0x66acd644641c84cb638b81de63760aff60ed8bab5ffd09795fa23d215f90f1ee5f4421ba5f2fdeee5ebcee5f5dd032dd5d06a59a5bf39d3a5bafac8c5af908cd58f87f2158550ce056eb0cc3556511fc541ee3ac53f08e0653de0391531edaa0511efd4450fd74fb501b71055015487e4bc13e3c4aa2d9084a7528c349ce25c849b7bd9d495a244b494e4b354928d85448d48d6a46fc9e734602f55d45d96f5144a5276d43cbfcf342b2839b42a77a9b42a2a40c4268ba384260f15b41a37f5041778be04174a18f416e5c283fb75e4c3f6af7753e7591563e70bac73dffed743de9876c3db588ca3d5622633d45a29b3cfbeaba3c55fb053a9ef4f83983e33f
  | 6, 2 => 0xaa1a58f5a967b509a8edd36da5a38837a500150fa4a5e337a3ff4a9ca3985895a3954a7ca32e88d4a30732c0a15648f7a0f1d8d59d544d899d1f6fec9d149ed09d137cb09b397c4a987c99cd95f17ba9959286bf93b22b159374a8b29317d48892cc13e3925c6e2e9257979f9136f73e912c7f73907948c58feb42498f8041d08da5724889a9dbc0888e2b7d881a6c7a880788e8853ece6c81e50c0781abf49e81729c497ebb14a77d6da2187bb003667b602fc37adef91e7a230fa47990861f795292f678c2347776ae9709766ca3b67522eb45751e14b673f2fc8a7361c2ea71f69db771eaaaae6d380ad06d2f75316c283c9c6b26dd0e69e39a5d690f83c5
  | 6, 3 => 0xea01995be9ceeface9732949e8c92918e7934b7be59d0667e53cf992e519d867e3671ea8e06545d6e021f484de970eb3de5ad10edd329d31dceac13fdc502ae6db5d54bbdabd96f6d9ec5d2dd9847883d88f1b14d6572792d2dbdfc6d0fd7416d0fbbdb5cf7e460ecd463606cacf28a6ca59f0dcca1aedeaca0f6ac1c9cdb810c62d9bbfc5dd817cc5700b44c5564e21c488fe9bc3999031c354cf67c20bbbadbf8fd7bebf67a6ecbc640ccdbc5f363ebb341e12bb2aee5ab81bfaa1b71e5a6cb71cf63cb6be870cb6aea840b6520438b5f0be62b42eaf3cb3e83135b32afe92b2a3e9edb1857134b13c38cab1259e0caea3e454ac8e07caab742de7aac65e3a
  | 6, 4 => 0xffd1ac94ff13f26afdd96a6bfdd207b7fd61eb87fc8c870dfc8adb6bfc4496c0fc34942dfbc71df5fba20aa8f71a1797f61500dbf5ccdcc1f19c9dd4f179e0def1506112f0dc2aa3f0504d65f0322c32ea1ba7e3
  | 7, 0 => 0xdd329d31bc640ccdbc5f363ebb341e1289a9dbc07a230fa4638b81de43cbfcf33d5622630d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4110100204404000210100304404004010150008804000e1010002840400c41010001840400841010000000400401000002840210c4201110188040006100000000031084201000084010080200801008000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x390810842121ce2118a110401090212102420c41
  | 4, 1 => 0x21c4121024080a10844121424090a1084a109488
  | 4, 2 => 0x204202090428501028211904548441
  | 5, 0 => 0x625656146c299a5539c02998b334c54b0ac2816a
  | 5, 1 => 0x19ae2a94b194ae2b566681e029965525652ac2f
  | 5, 2 => 0x63d704980932a0b2a8a4024cb294655c1c501545
  | 5, 3 => 0x205652b8845258c829450416b801252814e28060
  | 5, 4 => 0x8154b58cd02aca02ad5132583730ac6ad4a598c5
  | 5, 5 => 0x7018b08cae70daa5b9802956d2adaf281ee28165
  | 5, 6 => 0x2a4066b92b82c0e6bcc0281267c0a553ca04816e
  | 5, 7 => 0x4a9af2bd80514a5528c57b80d6952a58d6a7256c
  | 5, 8 => 0x4994032d8b1a8a54acaa794ab2816072429194ab
  | 5, 9 => 0x1bcaa5bc0628d6a2c14f01545501e0619832bc03
  | 5, 10 => 0x291ca50ca503970334c50152b514093046f62460
  | 5, 11 => 0x14a52aca1595237940c604052adea58d45024a5
  | 5, 12 => 0x3a9e02ba00015cb681235954b28203025c32a965
  | 5, 13 => 0x81560300a61ad832b8a05156452d6e180a6294eb
  | 5, 14 => 0x7116e180b06a5e33406c
  | 6, 0 => 0x4c1653156f2ad93580652ae052ad632956592d6e
  | 6, 1 => 0x2acab5acab296a55acac52d8b5acb4294b22ae05
  | 6, 2 => 0x598a529565594ae014ab72dc55b4652956d4ae8f
  | 6, 3 => 0x295605acc5194a52956b2aca5294a5295e52a965
  | 6, 4 => 0x294a55c96b5acb42a96b59565595652ad2b294ab
  | 6, 5 => 0x5acab2aca54acab2ae0b59565580ab2bcc579563
  | 6, 6 => 0x28ca55ba122b5655aca5028a55ad265d1455ae4c
  | 6, 7 => 0x5b92b634a5314ab5956f2ae0b294ab614a559405
  | 6, 8 => 0xb29685294adb354b5ad652956b
  | 7, 0 => 0xab2acab59565
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z4_208 : ∀ i, 208 ≤ i → i < 223 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 208 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 223 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split z4_112 (range_split z4_128 z4_144)) (range_split (range_split z4_160 z4_176) (range_split z4_192 z4_208))))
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
private theorem z5_800 : ∀ i, 800 ≤ i → i < 801 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 800 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 801 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))))) (range_split (range_split (range_split (range_split z5_400 (range_split z5_416 z5_432)) (range_split z5_448 (range_split z5_464 z5_480))) (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592)))) (range_split (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))) (range_split (range_split z5_704 (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 z5_800))))))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 371 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 371 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (20, 4), (8, 12), (8, 24), (8, 40), (10, 14), (10, 26), (10, 42), (28, 12), (30, 14), (16, 24), (18, 22), (18, 26), (20, 22), (30, 22), (28, 24), (56, 24), (30, 26), (58, 26), (32, 36), (32, 40), (34, 38), (34, 42), (52, 36), (56, 40), (58, 42), (60, 44), (62, 46), (50, 54), (52, 54), (62, 54)]
def r1sG : List Nat := [0, 2, 20, 8, 8, 8, 10, 10, 10, 28, 30, 16, 18, 18, 20, 30, 28, 56, 30, 58, 32, 32, 34, 34, 52, 56, 58, 60, 62, 50, 52, 62]
def r2sG : List Nat := [4, 6, 4, 12, 24, 40, 14, 26, 42, 12, 14, 24, 22, 26, 22, 22, 24, 24, 26, 26, 36, 40, 38, 42, 36, 40, 42, 44, 46, 54, 54, 54]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [68437049345028]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 17
  | 5 => 100
  | 6 => 81
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0e7e74cdb4a8d06d1ef6d4fcc51240da3ded92da2fe1d609198cd898ac4a4db839348b97cdb83bf6fb436ca58324a9c422eb9f3300454692dd8b08a25226d651a2742f7
  | 5, 0 => 0xa08667219ed9ae5f9da3a8e09d86193c9caf5de59c345a1f94cd36d093b4bb1e91a9c4f78f7571828c90ae34892cbbfb89151e2788ff49d688f1590b885fb0ff85328868823994117f0950ca7e9914317e7c88e17d4b0bf875d95ccb72442b7070f6cdce69392cdd69091138676dfa8666b561a76616f5f165bd9cd06543aa0c6467ba4a620fb0435ce287be579de5e155446f7e5185a5324b0698c84719ce5f4655219845b18fe13ea368e93d49e12b38b09b1133435823323528e831cca9f4308d7e94300ad86e2f8fd4a82f49adce2e2e9edb276720522468cc1d22f97d5c1f8553491de98f211d5b02cf1c739e2b0fcb7ece0a586bf6004ab14300005e83
  | 5, 1 => 0xffe6a194fd495be5fd2661ecfb1f0b6bfa274694f93533abf5b9a39ef2f76961f245c9b1f0cd18e7ef94292eebadd641ea31aa91e20e9909e1efa2a7ddceb740da1b39a5d7c8b2b2d5ad96afd49e8a2cd318a8b1d1af345fd0da0048c69ed2acc574222ab654f7e5afc1275aac491475a7a8ebf4a579022ba3475155a2548ec4a242fabca21ca0d3a15941a5a0a1fd15
  | 6, 0 => 0xd86d9421d5cacec8cc76b31ec2a3927fb8fa4c25b6cffbabb670a233b1e1d748afb786ceaf9bf0daaf3c8308ad0c9604abd82ef8ab49e3d8a85c9eeb9f91547c9f2d73bc984d505795a2cace93787a549373b4d792fd768e91ff336591288c2a8f0ad75e8efe3bb08cc61c418a9098ba85d4c82284de9fd17db383d37139adce712cf9036f018e5f6db4f8616cd73de56aa1ba5e579f2385546878094a5d770a4968b5bc46c3f1824137513d3ea55e6136864a9735c232b42a0c74922a07af1529a42bec28e1c41028d6cd9d27dd5e9b259ed19c23748122226651e72078518b1dec13431b2d707e19c299cb18c456a20fb67c480df60a700544b1e6005183e9
  | 6, 1 => 0xff679edafeb5ff2afdfd34e7fa9491ecf3cd266ceffe501aed7a84e4ec82c00de36f554fe3289260e308ba82e276f2b0e171decde0f17148dec720cedaa5b390da597dd8
  | 7, 0 => 0xd1229a47a92b7524a213004785d3f3cd8159b529616ad6cd5f32b75e1c67ee0b1a3d9d911a38d81415cffa9b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000154015401540154028202828282028280000555500005555aaaa0000aaaa00015541554155415542aa22aa22aa22aa25500550050005000
  | 0, 1 => 0xaa88aa88a080a0800154015401540156aa828282aa828285555000055500000000a000a000a000b41414141414141422222222222222220055550000555500
  | 0, 2 => 0xaaaa0000a0a000015401540154014002aa22aa22a222a225555550050505000aa000000aa0000000044004414541456a80002aaa80002a8055005505550555
  | 0, 3 => 0xaaaaaaaaa0a0a0a11111555511115554008aaaa8008aaaac444445544444455aaaaaa00aaaaaa000155555401555556aaaaaaaaaaaa8285550000055500000
  | 0, 4 => 0xaa888888aa8888895511511155115112aaaaaaa802a802a8000005500000055000000000a000a001414141414141414000000002828282d544555555445555
  | 0, 5 => 0xaaaa00aaaaaa00aa0154000001540002aa200002aa200000011000000110000aaaaaaaa000a000a0015555400155556aaaaaaaaaa82aa85555000555550005
  | 0, 6 => 0xaa88a080aa88a08154015555540155540002a8000002a805554000055540000888a888a888a888b55555554004400462222aa222222aa20011001100110011
  | 0, 7 => 0xaaaaaaaa000000ab1111151511111516aaaaaaa802a80000011111100111111888888888a8a8a8b55555511555555100002aa800002aa85555555550555055
  | 0, 8 => 0x15401400154014002aaaaaa82aaaaaa80000050500000505a0aaa0aaa0aaa0ab5555414155554142aaa2aaa2aaa2aaa5050555550505555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1e1850442e5850940608a80406087864284c5094061851240e4450940400484406084904063c50e40634009418005094060048b40e2848840e18284406080804
  | 4, 0, 1 => 0x4600094
  | 5, 0, 0 => 0x61850946a1c4a21c1143863c88228304184a153e08c0612a1c18a3c3943834018529f061851e5060430014a0c08f0c29418014247287061851d50e0c30a38a001820025039b1424d2992e185095
  | 5, 0, 1 => 0xe0c30a58a0018f0c2915830c284a9f063c30a50e1850954a0c1060025548300284a87501850954a0c08a1ca1d386141143834c185283004c50954a0c08614a7c181143943810c88228726284a45
  | 5, 0, 2 => 0x3e0c11312a0c30a1241439b26251287680430a50e0c30a66a7c186122d59030c2982870c4c51e50e0c30a62a1c30a601143834e19129f060808650c2848442a1d78a12b943ad0c28229f060848e5
  | 5, 0, 3 => 0xe1851e6aa7c086141143a00c2822870c284b953e2848e08a7c30a3c11439b5a1852b806185095280c30a12a7c606142543830c89828706dc30a50e0d68644a1db0a12d543001424229f06585095
  | 5, 0, 4 => 0x4a0c4a21ca0ca8600294f820c242287060510e54a0c30944a1c1863c89528a123822830c29da150ee968614a7c18d0c25438114382287369c98a5640c08614a9430a12115c031424728714787045
  | 5, 0, 5 => 0xe0d68a1ca7c18614c14f835a185287300430a50e6c09314a1cc0a12395e831424729f364c50950e1853108a1c18614f95e830c284a87061853c50e0d38a1ca7c1950c294f834e18529f061853b5
  | 5, 0, 6 => 0x3e0c10012a0c08614855f830c284a8314247215
  | 6, 0, 0 => 0xe6c31314258025061850950e1850908d583c2062848e6007c1810c29401f062848e5001c309441143830c284a460e0c31312898383820430a6001c186147943830d005096000c300142543af062848e63e0c300142583af06185096
  | 6, 0, 1 => 0x3e0cb8614258383040430a60e6c18612898383042848e63e0c30a1239801f060830950e0e18a1239839b0c2848460e0db06142583830d0c50960e0d386262983830c251046009418a1239438230185096001c181143943c2060430a6
  | 6, 0, 2 => 0xe0c30a1269949f06185096001c08614114007142470450f0830a121180070c28f0450e1a00a12118383021898a6007c30a12114383262848e60e0c11314258f830c4c50960e0c30a131183830c2848b64a0c30a12398383021850e6
  | 6, 0, 3 => 0xe0830a121183830c284ae6001c1a70c2943b60c284846001c1810c894007062510e5327c18614258383021850460e0c5091c1183830c284b560e0c30a3c1183831a1850960e0c08614c18f830c2848460e0c0ad0c2983c506185096
  | 6, 0, 4 => 0xe6c193142583830c2510e60e1898a121183ba060430a6001c18614c140030c284a15001c1ad0c294383142472e6001cc0614254f830c284a16001cd93142543830d1850960e6c1810c29839b062848e60e185091c118f9b06185096
  | 6, 0, 5 => 0x38330185096
  | 7, 0, 0 => 0x39b06185096001c186128943830c284846001c30a121143830c4c50960e0c30a1239838304185096001c1810c294007062848e50f081861425801f06185095
  | 8, 0, 0 => 0x706185095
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
  | 0, 0 => 0xfffa00009e0f87f89805860000f001fbff0ffe04df0fc7fcbecfb7fa9e0f8600
  | 0, 1 => 0xbecf860061f07807df0fc604ff0fc60420f03803d905c604b4ccb5c2610079fc
  | 0, 2 => 0xff0fc6049e0f8600becfb7c2ff0fc6049e0f8600413079ff9eff860361f079ff
  | 0, 3 => 0xffffc604b4fcb5fb41f049ffb4fcb5c3ff0ffffc61f079fffffffe04df0fc604
  | 0, 4 => 0xbecfb7c2becfb7c2fffa780700f00003000001f826fa39fb000039fbbeffb7fb
  | 0, 5 => 0xfffffe0761007804be0fb60041004804fffa380320f039fbffffc7fcfffffe07
  | 0, 6 => 0xbe0fb6009eff87fb000001f8ff0ff604b4fcbdc3fffa4805b4ccb5fa41304805
  | 0, 7 => 0xfffa0003b4fcb5fbfffa78044130483db4ccbdfbffcffffe000001f8fffffe07
  | 0, 8 => 0x9e0f8600ff0ffffc00f001fbf9f5fe07ff0ffe04ffcff7fed9f5c7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff001201eaf2ff8f950d64f1ff0076fe00ff890fffffffffeeffffa1ea00768
  | 0, 1 => 0xfee0d76ae150d007f95ffedfe00ff89000000000f950d64ff4ccf5c2fea0d768
  | 0, 2 => 0xe000d0001eaf2ff8feecf7eafea0d768000f2890011f2895015f2897e15ff897
  | 0, 3 => 0xfff0d76ffffcf7ef1ff0076ff5dcf5c7feaffff8fff0d76fffffffffe00ff890
  | 0, 4 => 0xf4cffdd2fccfffdafff0d12701500007000f289006af29b0000f2890ffffffff
  | 0, 5 => 0xe15ff897e000d000e00ff89000000000fff001201ff0076fffffffffe00ff890
  | 0, 6 => 0xf84ffeda1fff2fff1ea00768e00ff890f4ccf5c2fff00125feecf7ea01100005
  | 0, 7 => 0xfff00127f6ecf5e2fff0d1200b30022df4cffdd2feeffffa1ff0076ffff0d76f
  | 0, 8 => 0x180f2ed8ffffffff06a00120f950d64ff95ffedffffffffffff0d76f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 71 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 71 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 71 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 71 then wireAt i else 0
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
  | 4 => 19
  | 5 => 211
  | 6 => 209
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfea20e5df1fd3ebeefd2ee44d8db6bf0b8bde313aff676c7abe790a2a4271fd49c3ace179612838c81d4e50174305e7a620fb0435b69448052de8e584f21ca2145236b5d2931538a0fc1cca0
  | 5, 0 => 0x532acb90528422cb52199d7a51d410b6516275355102b79b4eef1ea54ed867214e7a27eb4cb6ff364a817baf4a51392f4a2dee0b4a1cb15748b25dcc462288da420539b541983163418a35ef414a981e3f6de0e93ef2dd233d66a3ce38643a2337484a4336864a97359d0d1e34c8081134b4ff163460b32e3448395a32fafaa63243e30f30c4e7632c88bfbb2b9d35782a0318a429d1acde28e1c41027f1f08b274050db2622237f255adc75238383e321d1b42520ed397f1ebc4ac51d1de9341cb729e11c67ee0b1b22e3601a3d9d911a0f227719c299cb17c5ec3e15cffa9b144a5c31118e0b630f12a35a0c99170a0af02e840a3e8ed4042c533401601b12
  | 5, 1 => 0xa1f23836a1a1b80aa198de699c6881b09bf3b6af99959cf09965c50f987826a295c9c4d694285a0292fd768e9019c3608f1df8f58f1084628e6c59458b94f4558b1c68248a0ce2fe8915ad858689eef685d3f3cd806a55287fc7d6a47fbaf07a7f5ce7057d908d537b4fa8c2786c19b376b2215a75c03452750af481745954d17255357e71c2ef12702ae5046fec06cc6fc7f4fa6ee2a9f66dab223b6b37cbab6a1eef18683ddf4d672fb01264efb2ba64e6ecd464249e5e63cf28af62c5624062236e735e2e5dc45d9345245d8dd7585cd4db0058260236580c806d57fba67057c137de5742664d56f1c5c1563b4acf55f9446555d155f6547fda7353dc6b40
  | 5, 2 => 0xec82c00dec5f75f1eb817cbfe98185a6e3de8d89e3593b1be3289260e22e67bde18ea52de0c1e849de9797cfde397c42dddcf638dd0a0572dbc13b40db2ef4d4d9cff411d8dec0b7d8989538d841d87fd7bc9d5bd7a5a397d601db27d3d43589d1a31f08ce5bb87cca9d51f8c91ea8dac868acb8c829fb68c7b504aec5b80060c417195ac2881bfdc2312fb6c20c41b5c167ac32c006df3cbd6a66f2bbfd84debb401678bac512b2bac42631ba8574e1ba6ebd5db78a0aa0b66531b0b655aab5b5f73dc0b556e343b448b408b3662a52b0431f81aed0d5b3ae78cc3bad157c73ac48da62aa0b2945a92b7524a8b1242ea73a2377a6c74144a5f7b527a33df567
  | 5, 3 => 0xffbeb03eff18bc97fe8898dcfe86762bfda2d6a1fb9959d6fa747518f8f8c6c5f8d96105f811840df5d37905f4e7cfe2f43e4f42f3d4d704f2f8df27f1f7811cf1031c3eee57f359ee2b10d1
  | 6, 0 => 0x482ccf6f4816f52145631431445e367d442f8a2f43f67592420539b54200743841ec718f41d6732741add2ab41782dc6414a981e4133e09a3f087e6b3b0dd745389af75a36fc7e4e3484217c3430462c33f562683330c951328edb5831c95a623086dc3c2e5c8bc22d8b32a72d4f1bbe29fd5252270fe1ba244abdba236fbba522dd9ca4227bf9862051a90c1e20ac6f1e19899d1be4061619b565d917b655ee16a6373315ebf872154376031539161d1355d8d1133c174a12c6d92711f623a910c692c60fcbd32f0f9f7bc20ee5572c0d603d620d4f12330c99170a0b5e997d0b281df30b12039908f072ce06c6225406a460a305271e1801dd37550095fe58
  | 6, 1 => 0x9ac66fc399ffdb2c99f2e1fe98532ea0961c57e190cb0ee8905e02728f166cc68cf1dec08c26b56e8be7ff488b32a04a8af176718aecb0f48ac78e468a2be4648a016f89893272f188253e4f86fa53828683d37b84dfda79818518767d1800dc7b62296b7b35d1fe7881bafb7800731176a859d5725c78906d738d9168cf341768699aef67ee39f266a04211655dc8f1650554026304fc6862a5bcad62865e7d61f41811616ad6cd5f06fbbc5f02363f5e5d17965a9958c65a447585582b078f581a250b5520dbb9547c4b6f53bd6499528e11454efda9b34eef1ea54eddb08a4e4b6a1e4e0866dc4d54d3a94ce1e6e64cdf4d914c849817494d3f3a48e9f6c2
  | 6, 2 => 0xedf4d34fed559ffbed2bffb1eaeccef4e7de3c41e718df22e707fc9ee6dc5e72e640298ae5223ad3e452fa95e3fe4f6be12916b5df87792adacb947ad70f1a9dd6177c6fd21eafadd1a9d979d0f31148cfe6903ecfaf19ffca9d51f8ca011d10c9da9c6bc9c4c38fc85d54a0c79a7315c6330426c62e3ea9c6231354c5cda1a8c3c15dcbc3b07b47c32cd01fc0914c90be66fc16bd4a6355bb7a2253b9f5ec8eb81aee53b6cb362eb6ae9b28b4b4a6adb28a5633b26258b5ad9b8ff1ad39bea2ac1fffb2ac1b3a35a9ad1fc7a921514da90a14a1a7d17460a7b25cbca63434f8a53f7cd1a403bdbda3fc1589a292d48aa2130047a0d445b49e8d53559cef1a32
  | 6, 3 => 0xffa517e6fe83d35ffd6f945ffd38dddbfbc51578fafa2682f939b6ebf8ea366bf70f6671f687ccadf65de482f48a2ae5f34d38eef2a1c37bf20d8e09f115197ff0e41255
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b9f5ec8eb88e7d9fb0c2758fa4e5cfac9e7b792b9c0899407d4cefea7d2307bf516275354a8681084a759e843ee011903460b32e2957f7c720b8053b12ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6880c4000090104800010a4210000304412000082902402010132080401820510000000021020042814400000002840000244090080048c12000068102402004102880000000000000324c820100030144000000200408010224100801200a201006810a4020000000008020224100800000610300000000060104304800009007100913200e301828218260104c1018c0000000308100120c8201
  | 1 => 0x6090a400010530480000000308080420c12000009190402008532080401026490080204c820100648144020081028800000405100002440620000000802040081214804010a05100802040a201004080c40200060288040082031000030406200000301c4020002018800000005080800280e201000881c4020085008800000042880802040e201000000000200110188000122071008000006100
  | 2 => 0x81100000018a2020000008400000064880800000e101000010a200000010440000004088080000c1100000019020200c9018804010203100003200620100689024020000210400019207100803200e2010000090202001102880002126090000420c5201004281c40200d00288040120031000021406200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 39 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3868c062c50a120c1880e182840608080
  | 5, 0 => 0x2804f014280f9e3a7079b346458a304470f2e58a9426485111640781
  | 5, 1 => 0x3a290b022bd02e22b5611567d50a5291391509d310147c0a5488d118
  | 5, 2 => 0x72e1ba34478f9f6cb1aaf68288ae2250f9966b17b23e44c1122c431e
  | 5, 3 => 0x142831c2a7df1330b0b10165481314f5e011e19db328a4f9a3ae8f1d
  | 5, 4 => 0x8a045448661214509cf8f562a14122b1a917a060331cfda913e456a1
  | 5, 5 => 0x94cd51c66719a322bd706545a4c8148d18f46618198eacb303e3e327
  | 5, 6 => 0x6674d988154b2260e2946691a35828b11
  | 6, 0 => 0x5228c541429e96154cb292328b5122a505052288d24a828a9a02904f
  | 6, 1 => 0x4742a91a2954d7674cb3d22f4b56ac811d62c06854a2a5ecfa954c0a
  | 6, 2 => 0x148ded3ad4c0a39e81058a9428a052f455047450239f51ed82280501
  | 6, 3 => 0x4b5aa11415a825a3580d641614a32ca4525a028555a85a50a2d50b16
  | 6, 4 => 0x2d5055152f68d62c29051522aa57416104f4146820a02a9162c46b11
  | 6, 5 => 0xac454d21559e961552853a88c50a408283da428b0aa82a898535e516
  | 6, 6 => 0x52b14100a402aa982d52520152a911
  | 7, 0 => 0x11464488a22291a3464489146448a3228c8a31445191
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 100 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 100 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (3, 7), (5, 4), (20, 4), (5, 7), (8, 12), (8, 24), (8, 40), (10, 14), (10, 26), (10, 42), (11, 15), (11, 43), (13, 12), (28, 12), (13, 15), (30, 14), (31, 15), (16, 24), (18, 22), (18, 26), (19, 23), (20, 22), (21, 23), (30, 22), (31, 23), (25, 24), (28, 24), (56, 24), (27, 26), (30, 26), (58, 26), (32, 36), (32, 40), (34, 38), (34, 42), (35, 39), (35, 43), (37, 36), (52, 36), (37, 39), (41, 40), (56, 40), (41, 43), (58, 42), (59, 43), (45, 44), (60, 44), (45, 47), (62, 46), (63, 47), (50, 54), (51, 55), (52, 54), (53, 55), (62, 54), (63, 55)]
def r1sG : List Nat := [0, 2, 3, 5, 20, 5, 8, 8, 8, 10, 10, 10, 11, 11, 13, 28, 13, 30, 31, 16, 18, 18, 19, 20, 21, 30, 31, 25, 28, 56, 27, 30, 58, 32, 32, 34, 34, 35, 35, 37, 52, 37, 41, 56, 41, 58, 59, 45, 60, 45, 62, 63, 50, 51, 52, 53, 62, 63]
def r2sG : List Nat := [4, 6, 7, 4, 4, 7, 12, 24, 40, 14, 26, 42, 15, 43, 12, 12, 15, 14, 15, 24, 22, 26, 23, 22, 23, 22, 23, 24, 24, 24, 26, 26, 26, 36, 40, 38, 42, 39, 43, 36, 36, 39, 40, 40, 43, 42, 43, 44, 44, 47, 46, 47, 54, 55, 54, 55, 54, 55]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 10
  | 6 => 98
  | 7 => 222
  | 8 => 77
  | 9 => 9
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5b8581add7dc12aac78e85aa7fed1d971c7e22f6ddb9c20655a7d242ae4b1c3202215df02464d98
  | 6, 0 => 0xb371f52cb03ee8f2af0da7baad81abe0acf52b42aa939139a9e3f95fa7fed1d9a23e79769c652068931f1a8a911aa5578c88f5dc8c5d7dc38a0becac89599a838665b59d7d4eb78a7b40b9687603a2dd75b819ad7452eaad7259fb086d96c7aa6d47fe9567ef3c8463413507628562b16062430f5ab50d4657cec00f561308b05216d0874783b35b450fcf4042f96bae416727b5413b2df83b7415ff3af245df352b909c33041a0d2e4551802dd6a0742c7ecd86285c6258285b7d98273698d5247d285622c34837202215df1fe10dfc18e378db189b9fe515df959b0fef4c4f0fdf25500e4271970bf778cb0494aa3f023e14c5014ff8f200d8e5c500c20686
  | 6, 1 => 0xfd85f194fb3b3221facc8115fa906062fa1cc2c2f84d177af0c8bc72ee676a8eece83e27e5d3fff0e291c940de9ccb9fdcf50e73dc6779cfdb64790dd840a72acff51fcecf7f66c6ce364cb6cb48c4f7c3bd291ec20c70eec037e7b6bf8a1525bcd131e9bcb5ee88bafdb843bacb4c98ba5c9b8cb4e25d70b4e178b0b4e12c9db4b532e0b3bc93ed
  | 7, 0 => 0x3a91acbc39ad638a38879a0737223166341b7b7933f8bf98338b145732f5b1f632c69f343257ee28315708a13146060b30a941482fa0d4092f953ec82f903c322de664b72de3d37c2dca65fb2cddb00c2ca863242bb7e6892aa75ad22854298526ebfa1426bbad5026230e0923b0b50722f210311f72fc451ee4f7fc1e0c97d61dcd076e1dc7c5df1daa88951ca1fc5c1c1e9c211baafe811b8240731a39cc121a2dd47819b7757918f5929716e3f63b1599514b14afea85147387c813c54b9e13495b6112a8bcce122391de10d730f70fcc143d07a09209072330e4069821270690e69f0682030e064c071e0613f482057257a4020a34950118105d00a57767
  | 7, 1 => 0x8e902fad8a7a9db883461925810ac0a17eed37017e6b005c7e62c7897a12260f78ec5c8c78d0df787879d86177540ede77323623760b20f27603a2dd75e78e8a7452eaad73e5a4f872ba3b116eb4585a6d96c7aa6d11c6576ccddb9f6c96dad26a41b07368e6746468c40f0e679a9a7565d5f46764b7656c639a5bfb628562b1627d29de622d0e0961862c03617fd3bf617ef17b5ed0c0195e4f53365d7e13575c8886c75c0895695b62bd445a711b145a4eb54a58c7185158a7c8105529dc495450c5244f2fba634ee248094e8e76284d21e0a34d194e6b4bce73ae47c2ddf3477ab96245bd00e6441f0b9443d9513043611f164340b35a427e802940e6327b
  | 7, 2 => 0xd3da6768d2e2b363d05f4c48cf829a51cf047b41cdc8ba32cd3ae17ac8c9026fc7b58e37bfd73578bf487896befb92b4bde508e2baf4be4abaa52b5cba506113b6db23feb54c23f5b4603763b371f52cb36c0fb2b341a868b1d56b86b0ec7e09aee5e214ae6c4ac7ad81abe0ac08d977aa939139aa530286aa452991a94f8894a927f774a80feb7fa807e656a6b3cf90a640a41ca63d7091a5d1f310a5b52466a42a80b8a30f43b0a2701509a160699fa13deac6a0f982e0a057b4f4a00525279f31eb719f2eb7e69d185a189bd4a9df996bf0539600b33f9575de8b93e836c793c41c019350940a9316e1b792d2023691869cbe9132cadd91248d7d9007a5c3
  | 7, 3 => 0xff478495fea38244fc4e747bfa0187f4f95b18eaf72f125df54a0a26f1e406f9f0be3d76ee0d2566ead54e4eeace13c6e73905e6e6cd35a2e6343ff9e6341ff9e5d3fff0e4aea01ae0b9caaae08bcb3fe010dfbadf4022ffdd9fe76fdc47429bdc20ac21dbb5b57bd9a7dbbbd8316a54d7d7b214d5f72ec6
  | 8, 0 => 0xe03fa7b4e010dfbad71460e3d5f72ec6d50030ebd24ac501cdc8ba32cbfdef38cb78c448c492f2f4c1ad5ec7bb5f66ffa42a80b8a304b735a04f7c21a022680c98c8770b97a2ad8896f519d991869cbe86c3604986bb2776859d96c68402ce37805efbd87ab7278679fc07f67985c097773a3b4c7584e2736e04382c6d7b8cdc6d6ed5cb6c96dad26bd02c76655e0be16438425e5f6ce3e65e4f53365e471a6358871ddb5883ea5052377d075111b38447e5621743cfd02242de07433f9ad3953cc1177733513a60327c9e7a315f0dca30b17a1b30a9414827d93e0026ebfa1426dddbc72547379b1dbf2e7914b7efae147387c813c64d7e108a262d0327c545
  | 8, 1 => 0xff123350fdf4a2a0f8037aa5f1dccc71ed070007ece046c1ec4ae460ebf3dd49ebeba476ebe13684eace13c6eaac3b0be50d18f3
  | 9, 0 => 0xf61649e1eab44034b749d50ab158ad0fb03b1c5fa42346303ef2c93017a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000ffffffffff00000000ff0000ffff0000ffffffff0000ff0000ff000000ff000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff000000ff00000000ff000000ff0000cccccc00ccccccffff000000ff0000ff00ff00ff0000003333333333333333ffccccccffcccccc00ffff0000ffff00
  | 0, 2 => 0xf0f3f0f0f0f3f0f0ffffffff00ff0000ff00ff00ff00ff00ffccffccffccffccff00cc00ff00cc000000ffff0000ffffffff0000ffff000000ff00ff00ff00ff
  | 0, 3 => 0xaaffaaaaaaffaaaaff00ffffff00ffff000000ff000000ffaaffaaeeaaffaaeeaabbaaaaaabbaaaaffffffff00ff00ffffff00ffffff00ff00000000ff00ffff
  | 0, 4 => 0x88cc888888cc8888ffffaaaaaaffaaaaffffccccffffccccffcc0000ffcc0000ffffff00ffffff00ffffffffffff00ff0033333300333333ffffffff00ff00cc
  | 0, 5 => 0xff00cc00ff00cc00ff33ff00ff33ff0033003300330033ffffffff00330033ffffffff00330000ffffffff0000003300ffffff00ffffff5500555555005555
  | 0, 6 => 0x33000000330000ccff0000ccff0000ccccffccccccffccffffffccffffffccccffccffccffccffccccffffccccffff0033ffff0033ffff0000333300003333
  | 0, 7 => 0xffffccffffffccff0000ffcc0000ffcc00003300000033000000003300000033ffccffffffccffffccffccccccffccccffffffffccffccffff00ff33ff00ff33
  | 0, 8 => 0xccffffffccffffffccccccffccccccffcc00ff00cc00ff00ffff0033ffff0033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x30200284286121410050c080081aa181010021460b040402860a0800a50c2410010a1c282020143050404028406080805
  | 6, 0, 0 => 0xc641013e3d83193c080806001828202014309060801d60c44101384183112a0809b6344448200418d19040400f6225410100618311040400860c44a9702018b112a0800a6084410100418314260801260e4410100418302020078e6
  | 6, 0, 1 => 0xc44a823e9d838202008126344458202018d112a0809f6349888202418302004069260e8c18202018325480801060c8c1820035910c2a0808060c44a823e298b112a0809f60c5410042498315060809f64044a82020183150404f926
  | 6, 0, 2 => 0xc44282020183190404f9065444a820201831e040400e60844a82020183912a0808060c44100208583092a0801260e0c10100758323120802960c5410100218303040401d63454100144983230a0808060c441015041830304040086
  | 6, 0, 3 => 0xc4448200418303040051d60c8c10052358319040400f60c8c18200858323040402965644a8202018006040400850c541013ea5888202008186348c18202018b11040051060c14101007583112a0809c62c0808020498d1112541006
  | 6, 0, 4 => 0xc14182020183112a080a860c78100143983912a0800a60c44a0200b9910c040401060c4498200b59615040401260e5410100498311047c51062c441013e4183030404f906404410100418d26225410160c541001a498302027c8126
  | 6, 0, 5 => 0x2c64101003d8311040080d60c2410020498323040052960c64a82027d83252a080316340800a204983112a0802160c8c10100218311047d39060c90a8200c18302020149d60c5428202018319040402f60c0808052218d110404f906
  | 6, 0, 6 => 0x2c5410100498319040050f6
  | 7, 0, 0 => 0xc9418202008380345410100498325040401024e19191040402970c4410100417b8646541010039c334485410100e6888304040107348c8950404038604040102439d11a225410100e191a5060808073444101004093862a099810049c325225413200e1929504040297
  | 7, 0, 1 => 0x3444a82660403862a0c1010075c311280998020e18a82020091d70c44a8304006b8612541820049c3113c5410014e18a82020148f73444615040403803444a82002983092a0808024e192912a0802d70c78a83040403864a452150401c31e2a0808024e18c91040400f7
  | 7, 0, 2 => 0x3494882020083862a09a810049c319225410014e18182020080f70c449820200838604040101e49c3112a0808062e188950404f90700188892a08030632541010049c31106080801ce18895040051d70c781010048738646449820201c315060990100e1888202014907
  | 7, 0, 3 => 0xc541320200738646541820029c3232a0800a24e188b82a0808070cd0a8304040386225410100ddc315040402d24e19a15040401270c4410014407b962208080203dc3242a0808024e18f15040400e70c8c88202008386225413200c1c31104d808020e1929448541007
  | 7, 0, 4 => 0xc8c889060803864a64a820201c311125410052e188892a0802173444a15040403864644f020201c31104e808020e1929504c80127344410100407b862a0800a2049c325125418200ee4d112a0808070058882020083062250a8200c1cd19225410100e1919904040107
  | 7, 0, 5 => 0xc441010040eb863c541001449c311120c10020e68895040051070c8c8892a08038622241010041c315060808024e188892a4c10070c94a1506080386220809f203dc325285410024e68a82020081270c44f0202008386225410100f1c323060808052e188bb2a080807
  | 7, 0, 6 => 0x1c895040403068044a820201c33f220808020e188892a0801070018495040093000c441013e41830304040121ce18c91040401070c44a820201f386225410100f5c3192a080801ee19a11260808070c8ca8202014b8604040292049c31104c808020e00303040401d6
  | 7, 0, 7 => 0xc09981004093800c0800a204983112a080805ee18895040050e70c44f020200eb800c8c18200298323220800a20e68895060808073444a820200938668441010041c323060808020e19182020081270c45202020083805844a82020180063c080801cc188942a4c1007
  | 7, 0, 8 => 0xc54101003c938034080802049832306080803ae19d95040401270c8c4830404038622541005235c3112a080c100e18895060802170c8cf0202009386225413300b5cd23220808020e88d11040401070c44a8202014b8622541010085c311285413300e19291284c1007
  | 7, 0, 9 => 0xc080802048eb8622504950401c3111290a8200e6888c040401070c44a8200287b80344410014418b112a080801ee18895040402e70c441820200838622541360201c3252a080801ce692912a0808070c94894040083863c080802049c31506080801ee18882020148e7
  | 7, 0, 10 => 0x58895040403062a0c10100c1c323325410100e00311120801060cd11830404038632080802049c323280c10100e18a82020093e70e8c895040403800c952150401800632080801ec18a8304005127001918202014b1a22099810041c302640401024e191892a0c1007
  | 7, 0, 11 => 0xc444950400938632441820201dc9a220808020e188950404f8f73464882020083862278a820201c3112a0a10100e18883040401d70c541001448738622080802039c3112a09d0100e191a42a0808070c501010040939a2254101003dc006225098200c18c9104005107
  | 7, 0, 12 => 0xcfc8950404038632541010075c006225410042c19191060800a70e44a820200eb800c44a82027d8319225410100e18895040052970c8c1820200938622781010039c315040608024e19299040401073444a02020083862a080805249c32322080801ee18895040401d7
  | 7, 0, 13 => 0x3112a0a18100e58895040401070c948892a080386220808020c1d6112a080805aeb08942a0808070c6410100407b86220c1001441c311040051024e00323120c10060c0c1010040938646541010049c3112a09a8100e18a9304040127
  | 8, 0, 0 => 0x302020081260018895040400e70c44a15040401080018a15040401270000323060808060019191040401070c64895040401080000311125410060cd11912a0808080c8c8942a0808080018a82640401270019291285410070018f15040401270068895040401070c8c895040401d80c44a8266040108
  | 8, 0, 1 => 0xcd08942a0808080018c91040401070c44a242a0808080018895060800a70018895040051270c44a83040401080018a83040401270c44a82020081280018895040400f70000d11040401060c8c895060808080c8c895040401280018882660401070000311040051060c94895040403080c44a8304040298
  | 8, 0, 2 => 0xc44a15060808080c44a15040401280019191060808070018895040402970019295060808070c94895040401080019295040401270c44a82640401280c44495060808080c44f15040401280018a82020090e70c8d2912a0808080018894040401070c94895260808080c44a15040402d8001889504040307
  | 8, 0, 3 => 0xc44a82020090e80018c912a080807001889504c808070018895040401d700188892a0c100700188892a080807001889e2a0808070000d112a0808060019291040401070c44a83040401280cd12912a080808001889504cc08070018883040401070018882020081270c44a82020080f8001889526080807
  | 8, 0, 4 => 0x18895040051070000315040051260018a820200812700191912a0800a70c94895060808080018895040402d70019a112a0808070019195060808070c8c895040401080c948950404012800191950404012700188a42a0808070018882020080f7
  | 9, 0, 0 => 0x311040401060c44a15040403800c44a82002983112a0808020e00315040401260c8c895040403864a44a820201c3112a0c10100e1889504040127
  | 10, 0, 0 => 0x3112a080806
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
  | 0, 0 => 0xffffffc800000bfffffff20000000c35abfff81a00bffffd0121f80010c35a007f81a0003cf83809787c038cf181e719d8f81aaad6e04d45702c
  | 0, 1 => 0x3c0040007e0004002940000017fc00c001e001c0f81bfd690121f80010c3ff007f81a0000c39f863989c1f9cf5a1e7f9daf818f2950001f97fd0
  | 0, 2 => 0xf3e0e025e3f00e3ffffff21f80010c3ff007f81fff033ffc79fe77ffc6c35a007f81af8000296fe00017fefff5a407fffa0040f003fe01f8003f
  | 0, 3 => 0xbeb5f8137f5c0f30ffefffe07ffef0000bf8000000befad7f84dfd703ebab5f813735c0f3ffffff21f8003fff5affffffa00fc000000de07ffef
  | 0, 4 => 0x8e1018111d0c013ffffe16dfd703cff5a5e7fffaf85b3d6801fe768000ffff407ffffff43fffffffffe803f30a5e18062507e7ffffff21f80016
  | 0, 5 => 0x3c005e007e00058f297fe01f941ff3000e18062000e7ffffff21880039ffffffc86200043ffffff200000293ca5ff807e5fffd05281fb2028fc3
  | 0, 6 => 0x300040006200043fc6101c7fe0010cfbd1e719ddff1bfffd79ffffffd6ff18fff1ff8f8ff3ef6ffc6777fef30a5ff80625fffc029686000141e9
  | 0, 7 => 0xff5affffffaf8fc02947800017fc600a50000005070000028600000029cfffbfff9dfffbffc6179c7fe3e16fffffff9ff8f8ff0ffe87fe07ffe9
  | 0, 8 => 0xffbdfff1ffdffff3c62ffc6763e2fc3bd007181dff03fd6b87fffe8039
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff80000a4fffffffe000029000000eafe0a012fffffc5407d029000000007e0a01203ff83aa07d7d27fff9c9e71fdcf89aaa526005453024
  | 0, 1 => 0xfc000001f4000000ffc540007fb40ff9c9e01f5ce89bf0000007d0000003ff157e0a0b600018d863808c1d9ff9c9e7fffcfa9bfffc5407d7fb40
  | 0, 2 => 0xffe0ea81f5f49fffffffe07d0290003ff157e0bfff03fffe7dffffffe6039c147e0bcfa000ffffe0007fb7ffc00007ffe01203f003aa07d0003f
  | 0, 3 => 0xfe949801f54c0900ffffff82fffff0000ea8000000fffa526807d53026aa949801514c093fffffe07d0293ffc00eafffe012fc000001f82fd6ff
  | 0, 4 => 0xfe949801f54c093fa526007d53024ff9c9e7fffcfa9bf00001fff80480ffff157ffffff03fffffffff82dbf006361800030567fffffe07d02926
  | 0, 5 => 0xfc008a01f40009bf18fae07d0c17f000060800000067fffffe00002919ffffff80000a403fffffe00002919ffffff81f5fedfc05ad9ff82acfdb
  | 0, 6 => 0x3f00001c7f00400ffff9f71fdffd9bfffe7dffffffe6ff9cfef1fdcf8ffffffffc7f7ff7f03ffff8001fedfc018d860000c159
  | 0, 7 => 0xff9cfeffffcfafc0ffe7c0007fb6600630100003050000018200000019ffffffffffffffffe7279c7f73e26fffffff1fdcfcfc0ffdd7f82fffd9
  | 0, 8 => 0xfffffff1fdffdfffe73fbc7f73e3f03ff157009ffd03f00183fff80499
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 68 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 68 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 68 then wireAt i else 0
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
  | 5 => 14
  | 6 => 260
  | 7 => 978
  | 8 => 434
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4e3c551ebae0b01cb9ab3f4b998c4bfacb0c692a4a48c638acc4db57cc0814b71cbf3e343bdf7fa417580b92c81485d24d40a9812a909af
  | 6, 0 => 0x43611f1642e2380a4258771c41730c303f27a1e03d99a5313cc117773c839ee83bd37f5f39d2002537f46bb03747122336bb698d32eec14b3204226431f3a76630b17a1b303cc72d2f9ae9462f1607bd2b9deecd28afb48a26ebfa1426c2811a254f6332243ad3c72402d8e521a0fbdf21855bd41f82f79c1e1c2d021e0e08631ab2e3be1a6e78b819b775791916829d18f22bdc182be3b61822ce8817e1af3c173fcca617384bbd155c002a153dc90f12a8bcce124fc72b11a9078110ed63b710e7a8670efd143c0b49edb809d8efbc09d61b67096fe20b095e84ee0715540106f6c79d055c6460043b350d0427ad5a0306fda902ed76e002911c0a012fc594
  | 6, 1 => 0x8091c2f1808ce6047f5540ab7ec3f2a07e56b3be7d8b0d047d52f4a47cd889d67cc623967aff20037ab59796789e74fc782415f177b539f573f06758728f9bea7248bc6371c3bb106fbae8706e4243826e0a654a6d11c6576c5e9d666a5676746a10d72669904ec9685489876737576a658e2dac651a900c650e41c364f7abfb64f1d1fe63a95d9d6114172b5f3c4d2a5f08e2d65ed604015de319535c76fb84591147ad58b75d3c5883ea50575093c95391b86c532cafce51d04770507e37c64fd6fd7a4da195334b3603154add3fb54accd0644ac5524f4a87dc2f4a1508f249b1cb3f49149a1f48e58c7a4881c4db48213b17440a401943cfd02243925793
  | 6, 2 => 0xbd15572dbc20e45ebbfbc9c3bbed9928baa52b5cba95af62b823e9e5b6db23feb4ed1118b4dee07db3347c9db31e3f80b3096afcb233a099b1e10062b03b1c5faf4585f2ae6c4ac7ae167fd3ae0b56ecac08f2b4abfd05e4ab9c9f94ab6e7098a7bee4c1a6eda4e2a63d7091a5f81852a56dac4ea4a694ffa206e277a1f6af669f2eb7e69c7f1488999f84f89896c5f6986db46a9851d99497b4d8af976b51809681cb10939b4f1991e25f78919631ea91880d4b9132a9c590ada8728f8cf8c18f66dace8f2c92718dfc68998de87da08d8e9d1f8b9cd37088d605128833a49e8783d446862144cc858e1df58461ad4f83319e9b832dfa39831cf51582435b52
  | 6, 3 => 0xfac83e9afa861961f79af572f61649e1f5786b02f524d58ef327328ff2bf1a1ff2a7d37af2193e2ef1943cdbefb035a7ef24b5f1ee7924ebee0d2566ecbe123bec1879e4eb9e1ad9ea85f4a9e9d2dd78e9c7467fe9153832e8a17cfce7a6d6ebe76a6c40e707d935e5bd2872e53dbff8e0b558c8e0addab3e08bcb3fdf7044cadf41938cdefd2283de5fa645de410d77dd580b4fdd57c852dd467f02dd293ff3db2c04c2daf62e49d840ff80d7bbfe2dd7633acdd70dd747d637c657d59c710cd2082ce2d11d8dfbcf683322cecc3dd5ce2f7354cd2f9a87ccb5aab0cbfdef38c89798d3c8597a77c737b39ac3c4a733c2ced4d8c062a8f4bf572015bd86a8a7
  | 6, 4 => 0xfebbb580fdf4a2a0fbfc1191fbada986
  | 7, 0 => 0xfcf05c80fa1b6220f8fbf640f7d0cdf0ed51c0e0ed4b88e0e69f5e10e481d260e3cb5fe0e02847f0dfa82c30db6ae630daeef0b0d16ec7b0cfdf2310c7d955a0c3025590c10da480bac83940b8caf690b7770420b45d6cd0acc9fe20abdb32f0a61674a0a3bf23b0a200d4a09a617b7098a34cd0918ed4008c04d1d08a8fb0e085cc2460812e9d208028ac807942f9006b09f6f06a947f10644efc80620bd3c05b2eac50573298d056af0ba04ddb573043502bc0429783903c4280903acc1d50331cac602c57eb202b9842102a69759024b5a4101e7038d01dfe0b301be086c01a5ef43019f51af01766d810095b9cd008576e5008025c000252651001c45a1
  | 7, 1 => 0x212bd5322118d8ca20fb4f1320c1d9bd202d969120044b421ff8840e1fce16b31f3e23d61ec8714f1eb906901e85d81f1e6fc2761dbf2e791d2535041d134ea11cfe81b51cb541a71ca711891c7c854d1c1b70571b9f5cc01b77905d1b60776d1b5236211aa0a2381a5d2a9c1a4879971a0a201f19d36066197293191969e4671969303719324a8919257c8118917f94184e84e3184d3c36182077a417bee38a17bd685317bc20f017a485a0176707ad1747ce4017384bbd16a0d74d167ebc1d1609134215e3d4b915befc291578ae8c15522f7013c64d7e13b639f4131e1067128628ed1182c6e9113fcc3810db2231107c28dc106e2b61103915950fe6c67b
  | 7, 2 => 0x3344a17a331102a831226240310a6c5f306bc8b9306461c73062345c304e4479303247ff302a880b2f2d333f2e3973762d48cd4d2d4599c22cf45da32cbc57412c7696b32c35d6762bfbe86e2b9deecd2ae3339f2a97eee72a3e986229c9cb4929be6d51297676152956b74428f983f828f8703f28acf73c289b7f93289b69732898a3ce28708577281e7a9427f9507627a1009427872db9273c4f3c273a431b26a960d426099ed525c5372925838850257200952565128125271dcb24cde72424a4de90245dbecd2422aaa323efb9852399309c232fdfb72316e1e122f4630822eebb1f22ae156b2296124d2271233222340de721d6d258219084bb2161cccc
  | 7, 3 => 0x4258c7cf42588bbb423d3c4e4222f01b41c5f7d741be98b94183d82441730c30415b109441588a4440bd4a3540a1669c405e5f21400015073fe1dd833fcfecc43faa68c13f02c1643ef2c9303ef2b2903eecfcd43d4d45463cf4fcd73cf1100f3ce2df743cb7623b3c0964e83bf0696a3b22fa393b1437703a99cd023a1fbb533a046aa138f9f1d038de45a83872f2083865c14c3853d1c9380f69e338032f1937f723b837ba5ddd375cfd2437410a9536a8270e367691923622fc1e3611028335d968a535c4726635ac22d835636ed4355b360135277ccd350e8d4334676613346473883434cfff33e34a7d33c1281c33bcc06d337ef3c9337098c033513a60
  | 7, 4 => 0x56ac9100569e151f5638135156337c8455784b9c555672e154faefe5548cc5b554617bf9544d5c3654452363532862f053272c7c52f219fd525c19a2524b30b6520b52db51e1ba9751ac192d519c3b7e5192c0e750c083ea50af841c508168075050e54d4ffb3acc4fb750c94ebdb7684e9f63764d6207e44d5b6d054d5516414d5415874d2f3c8a4ce710f94cd1a6274c9756d04bfbeabe4b9c124d4b4480574afc9a304add3fb54acf5bef4abb17904a87dc2f4a23df2849e27c2d49b1cb3f49a0cb71499b5245496451b74881c4db486b9cc5485e2aaa4828eedb4815a6f347e562174712418846da15bd45de9edc45c90f864559b20f447f5f9c442c5ec6
  | 7, 5 => 0x6678e44966484c306603f649649434126493563e644ffd276438425e632a33a4630147ef62bc2e5c62adb27b613ba4ef6137e48f60fb4c56605cf9925f4dc09b5f084a655ebfc50c5e7bfcba5e6d15f35e3d32e05dfc82eb5de69a595de319535db7a25f5d42352f5d3912945d0c7e285cf0c0825c8704475c7c04cf5c47f1045bc475985bc2e7e05b9b72085b96d7675b850fbb5b6d297d5b5840ee5aef23a75a79a54a5a5f46385a3cffa55a2e99a55a24f22f59cb15b45982a76f58fc5c9c58f9f4ac58c7437a58a0143c58871ddb5883ea50578a7e975735f67a571af9ba571a96485718f8f756f51c3656ed1c7b56d70a4956d3c25556cd3b8556ae68fc
  | 7, 6 => 0x7736549a765f42f5762971fb74e4177e74125043739f2b3973964a89738b1b1672c7a5f2727e079d722d819571faf0d171f64f5d71d3a0287162f4397162bd457148cf8b7101265370ddc82b70d99df770cd5ae470be6121707653cd70244ed26ffedde16fc2e55f6f93c2616f6ddda66f508a4a6f2eb18f6e7696f56e73d1506e52abef6e4243826e3412e76e0a654a6df9a8166df1abd96c5e9d666bb6c94b6ba70ca76b9b9cb66b8144326b78b4ba6b6f4ef26b298e046b024b4d6afd64966ac996826ac4e77d6a38ec4f6a10009a6a03c48169cae70769bc6b2669904ec9698f8f7768ea3717689eda766802b2e7676ca753676bb23d6767de4a66bf6d09
  | 7, 7 => 0x87f0a9ed87d4247987ca6cc487a7c0b9878389bf87499d308738119c87303edc86c360498698154f85c3ca7585c19340856a8c29846480f18444c2a684310318842aef1483e67b1b8394a9d4833e3f82832ab123830a5b7d82f711c7829a5eec828b485b827719248252eaa181eb355181aeace181976bb08168cc8a8147aab08130b34b80ceed008084d4d27f6227847f1dbf9e7f1a8fd67f18940b7eed067d7eadfcaf7e7f01357e7085547e04ecbd7debd82b7ddb6c327d841d297c85f1297c22fff67bec30057bd6c72e7b2874407a6bf5b27a5716df79fc07f679ef6f107978bf7b796641d978ec302a78d2caa578c49a0a77e5f75777c666a777a34c83
  | 7, 8 => 0x9ad61d679a82cc2d9a67f3379a3c86029a399e549a2a447c99c5d28899bb987e995d02aa993a6632990e95b298f5fe4c989a6e7d97fd6b5a97b4d8af976c8913974a5a399709d55196fce5c6965c958996389177959ee8589525ad5a94b701b293da0a2093593a8c92fb6e8992acd3a991b629f4919631ea91880d4b911fadd991176ef790cd29dd9078869d9032bced902116718f8cf8c18f7bf8f38f4ddcde8e46ca478e2a00f88e24afd38dabfb228d7869e68cb5433f8c86d0e28bc7411e8bb9cc5e8b7555028b5cebb78b537b518a65f2788a4f8b7f8a0fc32e89403b99890a652088f9edfc88d6051288b6d63c8869664f8856635b8833f551881a7216
  | 7, 9 => 0xa987160ea9536d8da93b3cbfa93978e1a8dc7571a894d850a7bee4c1a7b6abeea76b4f4da75d4f65a70c7473a6ff222ea6f8f8b1a6d679d8a672bf8ba59d7b87a56dac4ea4d45cc5a49c6728a4484375a4234630a3de66afa3bd8ff3a3b74bbea3a3d1d9a34e6e53a33be304a304b735a28a69a4a2785d63a26f432ea241a4fda228926ea1f6af66a14856ffa138fd27a0cfbfc5a0ca5129a0bf9eaaa06bbb55a06a0ba9a03a73baa0365c29a022680c9ff09b9b9f75ed569f0c24059ecf58499e7b41be9e11f3cf9dfb72369dd4a0cb9d97ea119d7c221c9caed7489c27b13a9c13384c9c0945a09bd8f2ff9bd7fb809ba70e929b5bb1f19b5a16b29b53791e
  | 7, 10 => 0xb6b0f2bcb6a9ab77b6897ce4b66db2f5b63e8ff7b60aa1c8b5fc712db5e1844eb59e2c06b59cf503b5902909b57e6b57b533f09fb52bb7ccb5227ed9b4fddd0cb4d28f2cb426fbacb4265a72b3c24a54b3c03e33b32f5becb28f99edb2466a4cb158ad0fb15730a6b14872c1b11b3480b0c74a2eb0c4a235b05ce45cb03b1c5faff56afdafdef203afb5dacfaf9cdcf9af1c0d65af15ab1eaecd9d6caeba08ffae8e3c58ae7a07f8ae49084eadf95653adf473f8add35f78adcd7a96adbb5be8adb1d04aad1aed5fad13ee5aad09eef0acf4fbe3acb391a9ac9b3570abd61055ab803d66ab6e7098ab3462c5aad1b77aaacb382daab8de38aa5f4264a9c1e05d
  | 7, 11 => 0xc9ce8d63c93615f1c8f98b0cc8766482c85246a6c7db80e1c7c662d3c72fa268c722d832c722c4afc71fc81ac6a09950c69e7be3c654fc98c5b84604c5aeb032c524134fc5164066c4f3c18dc426b911c3be4a27c33155b1c32e2226c1a1f633c157bd32c1438dfbc10c93d2c1009540c0ed612bc0b58cbbc0a94172c07672c3c04efcebc0324461c0115bb8bf9a2232bf8fc338bf6dea7dbef473febd906777bd569d44bc8f7c91bbf2c5fdbba2f3c3bb5f66ffbb35131dba9c640eba90fbf4ba35e8acb9cec865b9b4923ab97a58bbb9238bb6b88ec8b7b8572b6cb8261bbdb7d3b0e4b79e7655b749d50ab7401fceb714a43db6f40975b6c4937ab6c3f589
  | 7, 12 => 0xd9b225a4d8ed43cdd8d69c0bd8bf10e2d8697810d825c4b2d824896ad7db0a89d74112a8d71460e3d6fcb9bad6e1b064d6d8e7e8d6c4d20ad6b2b35cd64c4e03d5fe0fffd50030ebd4ada4aed4a7688bd47ce68ad466f399d40a27d4d3eac63ed3d3e2c2d3571d07d2b65212d2824f4dd27aaeebd24ac501d1c7e360d16ca0bed11415f4d06ac56ad032f1d4d02ab901d022fd4cd008a737d00843b7cee27a34ced1b316cda89e8dcd4ee83fcd4803e3cd43454dcd359d45cd197cd1cd03e566ccc52a17cc86101fcc78d20ecc6e980bcc67d89bcc5e9a47cc414862cbfdef38cb78ada8cb488ab3ca510f31ca286de4ca2828fbca1ff028ca17292dc9f3d846
  | 7, 13 => 0xec3e9ef2ec1879e4eb9e1ad9eb706397eb5ffc3feb4ba032eab44034eaac3b0bea8706daea4e9f6fe9e08265e9bf0dace991f997e9799f20e964c3aee935373ae8d36004e8bab8e2e887fcf0e8538ae5e848e2f8e8216d20e673c6dde645392be5dd2317e5705445e54da510e50d18f3e4c2d473e4a63fcce47fbc49e47b2b3be39e53bae2d1c9bae29557f5e28a04cae283c095e2380896e1e47322e186202be16bb0c1e08a5211e0783363e017b384e00571fedfb96348df38302cdf130c3cdefb491ade3eec65dd82a33bdd580b4fdd2587bbdd193586dd09945fdbebff0fdbc6559cdb61cf48db3dab48daf62e49daa9237fda50817dda3971f1d9bc7fd4
  | 7, 14 => 0xfab042fefa63f832f99310e1f9554771f8fffeabf89c1306f8810e90f8810711f8037aa5f7f54a0af7cbad09f7a84e94f75b3d8ef6a4b60bf68ec12af61649e1f60c94a5f5e6a71cf5d8d152f5ccef89f5c078b4f528b1c9f4fa1d32f4a423e9f4782ca3f42435d0f3a8a818f3a77070f396896af376b6cff31b8797f3031826f2eb2fbaf2d02965f280ddebf2670b65f21bf636f1fe0360f1f9061df195bf85f1923b7af16d981ff1649c4df1195156f0fcd919f0a5d202f047ce9cefaf0f89ef95be8def80087fef5e2fc4ef3f8a25ef335fc1ef2e9b0fef19a4d0ef14a663ef015542ee8f3d7bee894606eddbee4decc5cb2aec99ef6dec87d0bfec4ae460
  | 7, 15 => 0xff4da10aff123350ff0402b5feb95951fea4321afe7e7e7afe69f639fdeaed64fd5f990ffcb56f5efcb0afc1fc30d494fbbcb1d0fbada986fb795988fb6b568bfac83e9afabd418a
  | 8, 0 => 0x20bd10b42085ba6f1c7f660e1c567a591c3bd1d81c1160c61c02e4e51b30b0d61ae554351a52295d1a507ec019edd2a919b22bfc17c2485d167ebc1d167506e1155b070714c25be71444561113b478a2126ac74e11f546a6111d5c611106cdc710bcd6ce10af57190f970d4b0f88aeee0f52f7e70ed133ec0ecd7e060e532e160e50224f0de1f81f0db6ae630db3a33c0d359d660d2e3d660c9500f20c041eab0b15b6280af1fed60ae68dfb09efeca509d69a7108719fb807f0d02407540f0806d33f740626d8910499b2c10451cc9a0426a54103e572760306fda902f5fddb02c7e1c6020fff7e01c0cf2f019bcd0d0193adbd011dc73700f26ece002f4827
  | 8, 1 => 0x4cae6cf64c50a0f34b550f7148a30f48482cc71147aec13b46cd9c50465f78f8455fb1d04541e84843a4bde9424b4c7341cd32dd414c6349412582f0411da5b740f62fdf40b9cff8408d4406400015073fd89f2f3e0da1cd3d9f9c853d99f5103d88f5423d41059b3ce7d84a3c79d3023bcc4b8e3b6b92a33b4067bb3a9cdd1a3a1a9e38392a1219386dc675380b1a5e35db2393352b3a5934d1c21a34bd92e333e83ed833c0c90033ac49493263f9b83116eaad2ff1212a2f21b87a2dbb214e2d7c3bfb2d6782ad2cf45da32c9d909e29ac839628a5bcb425e0085924c4815c24ba3ed6244d7067241a19e723937e852358f6eb2205790021f40ce0214b2741
  | 8, 2 => 0x6ee55b736ebd78496e3ca8b56d97aec66d16df326c8cdfa26bfb0bf96bf2d3266ad542766a9da52b6a314b076999900369904ec96986998d690b8184690b0d396874221a685bd80f67e36ec2679e3ab867360e8c6722ad006716b47367108e52664a2e4d6608c413655be55d64ede01562a89ff7628eab4b621b7fc561318505611f66576114172b60f5b64260c081b7603fd0126013f4556001d5a75ebd6c475bcd8fcd59bf3e1358652e3d560409b255fdc57d55da7180555e780a53fc1e2653ebb6ee53e9ff7853ad13b65391b86c538ed0be537f76e65310cae852b2351451f0701b51529dc450c1bb7d509f8ca34ef5be6c4dcff4e94d2f3c8a4d2e4be9
  | 8, 3 => 0x9242763791ffdd07917f8e97909701198faa1b9f8f87e3d58ea1b5b78d8425078d452c7b8cb80d3c8cac4f718c90870c8c53b6888c0b847c8b9a7c8c8b3625d88b1d15ca8ac1d3288969c355895dd9a188c3fb85868acfaf861a5c8185db428985b3ccb184fccbd184d0ab2d83b31a7d836cb1a683490ab0824f20f6824ebd76816c4ed88130b34b8128f3f38077f7197fbb0c1d7f82a65d7f1e4fa97d57e2b57c3a52057b7c8fb07a98c0657a7938dc7a51c30478e4f5a278a93579779b444e76abcfae764401fc76374ac7752fd481751d0c7d749f06a773f742fa739f2b3973793d247278be20724ff73c71e3fb21712a2db970227bd66f36b6b86ef35e70
  | 8, 4 => 0xbcc844cbbc41653bbbfbc9c3bb553d6fb9daa94fb7f96484b750509fb6b375dab60aa1c8b4ed1118b25ec8e9b158ad0fb14a7c74b0b06ff8b0316723afabcd08ad70b361ad48081dacab5189ac584a90ab858806ab7128a0aa70fe3da99d0106a9536d8da8d53ae9a888922ba7de7870a7697e48a7420870a6ea9da8a6bea662a643b4c5a61c3eeda5ef21d7a5dd0329a558841ea54e664ba4c9dd97a3dc3944a3ac4ce79d3b975e9c6b500d9c26fc249bed4a379bea8a5f9bce994c9b0132a19a8d182a9a7af97c999e3acc98e639c897b7adba979476b897941ecf966e67f096608734960bbbd995f96264958aec4594dbd1b49492ddb29406f9df92e1305c
  | 8, 5 => 0xde2570bcddb2f137dd44ebefdc851221dbff73e2db747efcdb2c04c2dae5b725dae1e332dab6ff36d9e2caf7d982c8fbd80e38fad7ca020fd7c1c93cd753c3f4d6a4388cd6363344d4f48f2ad4b5a9d7d3f99519d3d6fe7ad35f5289d2c7c583d23eabb7d1c37e0ed175aa0ed118e234d111535ad0bc3a17cff609b7cf54f589ceca0d03ceb7c1d8ce904c00cad7f953cacb121cca94fea2ca8c625dca1e5d15c9ad816cc98e47ffc8f91191c82a4e78c7fd48dcc7bf284bc77d5d96c76b3ee8c66c1ee5c6579413c6457565c613a061c5af49adc58557c3c4cca2acc3753fb4c2157f87c016ba9bbf942fc8bf75efa6be769f18be2c3e52bd95ab3dbd15572d
  | 8, 6 => 0xff33d146feceb7ccfc453af5fbcfa734fbadfa39fb3c38d9fb1f7172fac83e9afabb6945fab21684f98cef47f8efc2edf8437cc5f6b00b97f4ed8e48f4da989ff46969daf3c7c4c5f303e5cdf29f8f19f28c5bebf1de1c4af179c596ef6634edef2e9b0feecba126eeb98278ee9a4055ed6973f8ec663512eb406b8feb1c83bee9f6ba3be9b88a37e9a376e3e9877a69e8a9e5dbe892c0b4e78c552be76e1fb8e4386609e3cc9162e3a3bb46e27df1c3e1f09bdde1edd638e1c02f6ee173acfedf5c7d15de7c5035
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54de5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b40748eea0e187959437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd1826e42438269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x328a01c60000354d4028c08008c9a80518080000058c5200001b20b21a600000000a03880c006482c64181001190280e3010030a86a1860000514c9320c0800a298a8618000006038123000022a03014604000000003840c000d28a64181000003500a20300000000000020000000000010008c81407181000193500a3020000000000000004350c018c00000022a05101800005400e200ec9900b1928021d46016431003b06482c642008650c4500e400ec9900b192805d843416431003b28602c86a00760c9058c8402
  | 1 => 0x2326a0246000046416324c040000000050818011931412300000000301c400003154c414c000001014071808010d4301230000000070244000025402038c0400c2a1807180000d94500e3000020a8a18a6000045514038c00004a81407180800c8058c930100318828246000043416430c0000c2a9882980000060590c300003026401c602003140e048c000042a9062981000003200a2030032a0702460000464d4028c0800c299005181000d5038123000021a62a1860000000d502880c008a80405180800c535085302
  | 2 => 0x1826a10260200354d4028c04006c82c82980000c9058c83010021aa620a60000464c5430c0000a6a9882980001454350c300000000000000600000d4028804000d28a861800005543012300002180b21a6000016016430c0000c2a18091800010d4150c300001aa030246000046016430c0000002180710000000324c82030032a860246000046416214c08000022807100000d53501230000192640046020046416324c08000000000001000990540e301002320b1026020025494038c0400c2a9062981001050590c300
  | 3 => 0x2180302460000434d5048c000003228071800001a531053000032a6401c6020043114038c00008c01c09180000003200e2030021a0301c600004340e048c0000ca20a07180000d91541230000282649906020006941320c0400641280718080000000c81030000c0501c60400460d5048c00008298a86180000c932006302000000b21a4000025494038c0800a282c861800010d01812300001322a81c60400614c8038c080040a90609808018d4140e3000020aa2a1860000604c8028c04006402c64981000000000a104
  | 4 => 0x501c4040000105430800000029062901000002500e2020000082824400000009503880400001a805101000004540a201000004a01c402000000a038804000021803100000000540e201000002a82440000000d404880000001020710080000324062020000064814402000014543080000000040510080000324c820100000030244000000145320808000028264100800004350c2000000062a1840000000c93208080000218091000000031412200000006a8144040043016414c0000c0a9060980800c83500a301
  | 5 => 0x6a8144020000055038800000022a07100000003200a2010000062990404000000003840000000aa051010000032006202000006401c404000014c414800000022a051010000005881201000006a1024020000105314800000019007100800000080e201000006a82440000000c5038808000002c8610000000000c91030000003014404000001621480800001aa42901000000540a201000006401440400000c903880800001a84290100000304c8201000006081c4020000105038800000012a07101000000180e202
  | 6 => 0x4a01c40600000d5204804000018240900800003240a203000000b18a404000010d3148000000290609008000005905200000000b1924020000115314800000022862900000002140e20200000608144020000016320808000021a031000000032402201000006481c4060000081028804000021a09100000003240e201000000b19040200000c9028808000002c6490100000058c120100000a2a1a40000000c8008804000018a07100000003148520200000628144040000055038808000021a07100000002140a202
  | 7 => 0x32440400000006408100000000c5100000000020a20000000003144080000000010808000000085102000000000c2040000000430400000000060880800000000e10200000000142040000000204404000000009080000000000a101000000021a2000000000320404000000064881000000000e101000000000c200000009503880c000021a829000000053505200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x706000102010305040302020100
  | 6, 0 => 0x232221201f1e1d0a1c1b1a19181716151314130d121110090f0e0d0c0b0a0908
  | 6, 1 => 0x1d3b2b373a0939383736353034333231302f262e2d2c2b2a29281a2726092524
  | 6, 2 => 0x4f4e4d394b4c4b4a491618480b47461145440c0b434241403f3e3d3b3c2e390a
  | 6, 3 => 0x5d0b5c135b5a0d57592148311a0d1858511f2e0b57563d554c0f545352511f50
  | 6, 4 => 0x186b6a4f33695768670960414b660c3465146457631d126258610b13605f0a5e
  | 6, 5 => 0x57263b3b7072351d373758331a3242712e706f26091b4f2d6e2d216d0f3a6c49
  | 6, 6 => 0x4f4678293d5577575727660c2425764c201e3b09196175181737740973583a49
  | 6, 7 => 0x49484c807f6f36587e511f7d7c21730f7b1255097a6c790918534c1f4a6a5652
  | 6, 8 => 0x82395381
  | 7, 0 => 0x9897969594939291908c8f3d8e863b838d8c578b8a89128887860b1285841a83
  | 7, 1 => 0x8d4986a896a7a6a5a485883d9fa3a2a1a0868c899f9e9d8e499c9b9a453d9699
  | 7, 2 => 0x573daf8d95989f923d96b1b0abafae96ad8dac908c98a898ab968589aa0f9fa9
  | 7, 3 => 0x573b9aa196700b94a5aba39f8e9486578398a8b4899f8884938c8eb3378c84b2
  | 7, 4 => 0xae8d858a3d378db598b93db857b4b712b6a088b0579f093d88abb5939912a096
  | 7, 5 => 0x9fb1beb588bdbcb73757958e5698578398b8b58eb098ab4cbbba899eb54d57b0
  | 7, 6 => 0xacb0c5a170c4a1923d3db80fb59ec3841a12c288c18ac0bf3d12b545ad983797
  | 7, 7 => 0x12b6c88dc4c21037c2bf57c98912beac8ab3c8b586b98ababa96c798a0963dc6
  | 7, 8 => 0x933d89cfbece128b9f0bc1838a8c8acdcc3d123b8b0f56cba8578b787045ca0f
  | 7, 9 => 0x8c860b96a6a5d4a01a86caa10bd39aafab12d20989d1d08b9aa29997880b948a
  | 7, 10 => 0x9709b593a48b8ca06ba30bbd57708e0b0f99b05698aa3d4d8697a99c98aa8e22
  | 7, 11 => 0x94cb70d3bda7b09f85969fc589919fc5560f3dd48ec9acaf578d498bb990c370
  | 7, 12 => 0x570bba574dbe3d8c0f45b9123770a78cb637ab95128dab0f498ba088a1ab96b5
  | 7, 13 => 0x8ed1a7d937128345bf3bd8d7983b8e1cbdbf8eb5d68d8809afaf576bcdd58dc3
  | 7, 14 => 0x579d0fc4a18612b59298b570940b8a3799c598889ca0979f8e3dbcb5b5b99689
  | 7, 15 => 0x8ea04c975786370f709857c7888ecdd6da8a3b88988aa8d6b08b09b7ba898ccd
  | 7, 16 => 0xdb574583a8c18f373b88da86963b8a98289e8cd14d9bad70adb8123dc2d13d12
  | 7, 17 => 0xc08cab8437b1459fccb2a0af3d9f5796910f123bad3d8a571a9fa0dc888aaf3b
  | 7, 18 => 0x9c493bc612ab98d09bd3837098b5ab8e8d989c869cdba64957d4378a8886c5ca
  | 7, 19 => 0xd1b098ae4d8885379fb5898a98ce0f860fb60bc0d7bd908b0b8ad6969acd9793
  | 7, 20 => 0xcd3d9f09b5af959996aba08b57ddb08b3d0f86a991968994998e57a586d7bb89
  | 7, 21 => 0x70af8aaf12baba84ae8d12b588c1d257bf3d128db598b9a196b1b788b986ba96
  | 7, 22 => 0x86abbe92ccb3b6b5b0708a563d12ac86c256c61a9fb0b84592a7b0b0d5d9abbb
  | 7, 23 => 0x8eb0b7983b1aa79ac19b3d9fd04c864545093daf9d99b5b49637de12bf8c574c
  | 7, 24 => 0xb459ea29db0b8a01c0bb34c3d126b97961a0bdfbe9f4598b549985788c18cb0
  | 7, 25 => 0x8ea0ab45e1dbd29f83128e1ce0898ed6db89d50b70d845c88d12b00faf709fa0
  | 7, 26 => 0x985b0ca3787c089be8c88c5bca08f70b937ac3dce12495793e28bad6b9ab5bb
  | 7, 27 => 0xb59a120bb98c9170b1af9549b6dd579a9c8b98c109b5d9a2cb983b56bd9cd20f
  | 7, 28 => 0x89ce94b512d898c61cbba1bdd688ae70decdd589d48d12c3c2b71270379637ac
  | 7, 29 => 0xc28ac957898a99bc9637afac9698d196968a8809af0b3d8ba0ab8d703b9c9d84
  | 7, 30 => 0xbf8d3bb2a6928db0b5378cd2c589c33dba49
  | 8, 0 => 0xf0ef3de9ece9ebe8eeede4e9e33deb12ec57e3ebeaba0b0fe9e8e3e7e6e5e4e3
  | 8, 1 => 0xe8e5ebeef3e8ebe9ecf2eaedeb45e4e4eae3efedf2f1f0ed70ea12e80bbae5eb
  | 8, 2 => 0xece55757baf40fe9ace5eff3e6e4f3ebf4ba57ecf0e7f5baecebbaed57f4efe8
  | 8, 3 => 0xebefecbaf4f0e8ebeaecf3e657f0e43debacba12ecf5e6e7f6f4ece4e3eaf5e7
  | 8, 4 => 0xbaeee9ebe9e4e9f60b0bed45e9f3f0f6f4e7ec0bbae6ebf6e6ebe8eaeee93df2
  | 8, 5 => 0x5770f512ecbae6e8e4f5eeed0fe4e9eb57e60fefe4f1f0e30fe8f2edf1f2eee8
  | 8, 6 => 0xe757ecf3f0e5f6e8e4e4ba57f0f6eee5f1f3f6e7eef5e912ecebe6f1e4f6f4f2
  | 8, 7 => 0xefecf3e5edeebae9f6eb57f5e8f1ece4ebeff3f1f657e83debe4ebece8f1e4f5
  | 8, 8 => 0x12ece8baf2eaba0fe9acf3eef2f1ede9eaf4edf0f5e70b57e757e8f2e4e3f5ec
  | 8, 9 => 0xeae9e3f2eee5f2eabae9e5e8bae8e4e8ed70f50bec573df212e7f05770f5e945
  | 8, 10 => 0xf657f2e8e80be5f6e4eb3de8f4e5e6eeede4e9f0eaefebf3e857ebeaecf0f657
  | 8, 11 => 0xf4eff145e8e757efe4e812e80ff5ebe8ece4ebf4f2ecbaf4e6eaebe4e8f1f2ea
  | 8, 12 => 0xf5e6e5ece4f43dedf3e7ece6e4f5ece6f5babae4e9eaf157e6e4f145e4eeba45
  | 8, 13 => 0x57f6e6ba57ace4bae5e9edf0ece7eef6e8e9
  | 9, 0 => 0x45450b450f57450b0f0b0b0f450f450f450b0f570b0f0b450f0f450f0f0f0f0b
  | 9, 1 => 0x4557450b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 222 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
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
private theorem z8_64 : ∀ i, 64 ≤ i → i < 77 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 64 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 77 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 9 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (54287081047904464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129323__k11_aux

theorem PEqualNP.Outside.V_meta_129323__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54287081047904464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54287081047904464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129323__k11_aux.upper, PEqualNP.Outside.V_meta_129323__k11_aux.lower⟩
