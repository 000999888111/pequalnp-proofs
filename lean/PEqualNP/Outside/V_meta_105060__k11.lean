import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105060__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffccccffff0000aaaa000000000000ffffccccffff0000aaaa000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccffffc0c0c0c0000000000000ffffccccffffc0c0c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccffffc0c0eaea000000000000ffffccccffffc0c0eaea000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffff0000ffaaff0000000000ffffffccffff0000ffaaff0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00fffff000ffaaff0000000000ffffff00fffff000ffaaff0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccfffff0c0ffc0ff0000000000ffffffccfffff0c0ffc0ff0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccfffff0c0ffeaff0000000000ffffffccfffff0c0ffeaff0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (33, 49), (34, 98), (35, 51), (35, 99), (48, 49), (48, 112), (50, 51), (50, 114), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (96, 98), (96, 112), (97, 99), (97, 113)]
def r1sG : List Nat := [16, 17, 17, 18, 19, 19, 33, 34, 35, 35, 48, 48, 50, 50, 64, 65, 66, 66, 67, 67, 96, 96, 97, 97]
def r2sG : List Nat := [80, 49, 81, 82, 51, 83, 49, 98, 51, 99, 49, 112, 51, 114, 80, 81, 82, 98, 83, 99, 98, 112, 99, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73749477077328, 38565641867313, 73817924915298]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3f0f33b8cc8376ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fd2a5fd7f5f33b8cc9776ffeaad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (16, 80), (18, 82), (20, 84), (22, 54), (22, 86), (34, 98), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 80), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (96, 98), (96, 112), (100, 102), (100, 116)]
def r1sG : List Nat := [6, 16, 18, 20, 22, 22, 34, 38, 38, 48, 50, 50, 52, 52, 64, 66, 66, 66, 68, 68, 96, 96, 100, 100]
def r2sG : List Nat := [70, 80, 82, 84, 54, 86, 98, 54, 102, 112, 54, 114, 54, 116, 80, 70, 82, 98, 70, 84, 98, 112, 102, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [110046293149264]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf03fc0003e3ecc31b9038df5ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf23fd0a97ebeccb5b9579df5ffeb6f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (33, 49), (34, 98), (35, 51), (35, 99), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (48, 49), (48, 112), (50, 51), (50, 54), (50, 114), (52, 53), (52, 54), (52, 116), (64, 80), (65, 81), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (69, 71), (69, 85), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [6, 7, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 33, 34, 35, 35, 37, 38, 38, 39, 39, 48, 48, 50, 50, 50, 52, 52, 52, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [70, 71, 80, 49, 81, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 49, 98, 51, 99, 53, 54, 102, 55, 103, 49, 112, 51, 54, 114, 53, 54, 116, 80, 81, 70, 82, 98, 71, 83, 99, 70, 84, 71, 85, 98, 112, 99, 113, 102, 116, 103, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [55144213794870, 111150334627910, 73835173261666, 73766905733702, 57343807475766, 110046311035216, 111150589169713, 55410249060450, 42980868313393]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 85
  | 7 => 36
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x80091925
  | 5, 0 => 0xe2b3e189cd5baa2fa57374739f3ae2286cd50cf42c4a6dd5
  | 6, 0 => 0xd1b30fc8ce11ab03cb219187c9410d48c722e95dc6ff8b21c1245bdec077cac1b91d70d1b7f6d7e9b4dfe173b339bef8a4fc1e0ea1f9c83c9b19da83984a0dd7975879ff92832a08883462838618834385c3903d7ceb133979e044d479a8a9766f50da296c531d8a6bfe2a8468a04e1867c37bdf64980b2962950ee95fce0b355f13207b5ef3aa245ecbecbc5dd3c8635ce866d35abe33c854e35e65507a9e874edae85f4c026c3249ff6ff249d7b28a48284e9c46364dc54525b6f4352e761b26fae95e26c2aed01e9211461d52378c1b03a8d6191661a418eea43c182a5722135bf4211169a37f0e0204c60c0256310861fe9d07a2669801739f5200590545
  | 6, 1 => 0xff3818ebfd351cabfd0d5f43fcf6bc6afcb86c3df9170778ee80593beda32f29eba032e9eb787581e7d710bce477c04ce422cd46dfbce780df952a18d81f8095d52f0985d3ddc970d2e2d68ad20785f6d1dacd30
  | 7, 0 => 0xff3818ebfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0ae8b23179c3a8c3992f883ab87baa2dc8381e5777fb5030879675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d164bfc89164980b2963548af560f6a6645fbc4a4a5b2202474c026c32292c55cc1b195de414543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c0aa00aa0000000000aa00aa00000000ff00ff0000000000ff00ff00000000cc00cc00cc00cc00cc00cc00cc00ccff000000ff000000ff000000ff0000ea00ea00c000c000ea00ea00c000c0cc00cc0000000000cc00cc00000000ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff00f000f000f000f000f000f0f000f000f000f000f000f000f000f0330033003300330033003300330033ff00cc00ff00cc0000000000000000cc00cc00c000c000c000c000c000c0ff00cc0000000000ff00cc00000000aa00aa00aa00aa00aa00aa00aa00aaea00c000ea00c000ea00c000ea00c0
  | 0, 2 => 0xff00000000000000ff000000000000ff00ff00ff00ff00aa00aa00aa00aaff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000aa00aa00ff00ff00aa00aa00ff00ffcc00cc00c000c000cc00cc00c000c0f300f300f300f300f300f300f300f3ee00ee00ee00ee00aa00aa00aa00aa
  | 0, 3 => 0xff00cc00ff00cc00ff00cc00ff00cc0000000000000000ff00ff00ff00ff0000000000000000aa00aa00aa00aaff00ff00ff000000ff00ff00000000000000000000000055005500550055ff000000ff000000aa000000aa00000c000c000c000c000c000c000c000c0000ff000000ff000000ff000000ff
  | 0, 4 => 0xff00ff00cc00cc00ff00ff00cc00ccaa00ff00aa00ff00aa00ff00aa00ff00000000ff00ff0000000000ff00ffcc000000cc000000cc000000cc0000ff00ff00aa00aa00aa00aa00aa00aa550055005500550055005500550055ff00ff0000000000aa00aa00000000aa000000aa000000aa000000aa0000
  | 0, 5 => 0xff00f000ff00f000f000f000f000f0ff00ff00ff00ff00ff00ff00000000ff00ff000000000000000000000000ee00ee0000000000ee00ee00000000ff00ff00ff00ff00aa00aa00000000cc00cc00cc00cc00cc000000cc00000f000f000f000f000f000f000f000fff00aa00ff00aa00aa00aa00aa00aa
  | 0, 6 => 0xff00ff00ff00ff00cc00cc00cc00ccff00ff00ff000000ff00ff00ff0000cc00cc00cc00cc00cc00cc00000000ff00cc00ff00cc00cc00cc00cc00ccff00ff0000000000ff000000000000ff000000ff000000ff000000000000550000005500000055000000550000cc00cc00cc00cc0000000000000000
  | 0, 7 => 0xff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00f000f000f000f0ee00ee00ee00ee00ee00ee00ee00eeff00ff00f000f000ff00ff00f000f0ff00ff00aa00aa00ff00ff00aa00aacc00cc00cc00cc00c000c000c000c0ff00ff00ff00ff00aa000000aa0000550055000000000055005500000000
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aafc00fc00fc00fc00fc00fc00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x2830e246285062c4805140c38900a14188080141810e18028506082005
  | 6, 0, 0 => 0x7018e082403000a0c88412018005063821b00c002831c10d0060014184126403000a0c2070c0180051c1031800c141971c10b0070014a8e0824a3000a0c70426018005063890900c0028322246806001418e082463000a0c70420018005063c20900c002831c186806
  | 6, 0, 1 => 0x1418e089803000a0c207400180051c1101800c00283021c480600147044c6003003c0c704129580053e3920900c002831c11180600782831c1113000a0c7091a018005061c48d00c0028e1234c006001418e088403000a0c7201a0180053e0c38900c00f05063821d6
  | 6, 0, 2 => 0x141842ca4030006382010c01801e0a0c7040cc0018e08592806000c20952940300063960412018005061112900c002831c115806001418e542403003c1418e0859801e0a0c20952c0018e08892806001418e08a003000a3820930018005081c49800c013831c044806
  | 6, 0, 3 => 0x7828e0824c3003c1418e0881800a063820900c002831cd44806001418e682403000a0c7221a018003663820900c002b21c10480600782831c246b000a0c70462018005061c48060c002830819480600141af0824030006382064a01802e06382095ac0018e084d2806
  | 6, 0, 4 => 0x1418440a403000a0c704720180031c104a500c001840e25280600382093094030006382204a0180050638b0d00c002831235480600141840e8803000a3822230018005063823800c002831cdc4b0600782831c104b00063848d4a0180362e3820900c00f0506103896
  | 6, 0, 5 => 0x2831c10b00600141840e5803000a38216300180050639d0900c0028412a4c006
  | 7, 0, 0 => 0xa0c73d082403853e0c7041201c2831c1049800e002831c10480600141840e2403000a3820930019b05063820900e002831c1100060a0c737082403852a0c7041201c005063848d00cf02831c104807001418e0818033b0a0c7041201c2831c104805ae9c2831c104807
  | 7, 0, 1 => 0xb0418e0824038006382094a018005063822200c141c01c1048070a0c704120183803c1418e082582bf063820900e782831c1048070a0c7042c24038506382094a01c2837c3820900e1418e080448070a0cb8e0824038506382241201d705063820900e1418e08246807
  | 7, 0, 2 => 0x1418e085803000a0c209520182831c1048028e141c21c104807
  | 8, 0, 0 => 0x2831c104806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf07803cc00000ce8000ff000ffff8000000fc1cf778e300000ff007ffccc00000fef803000001cf70000fffff00000000
  | 0, 1 => 0xfff00e0f87f03f0f00e0f87f03fff03e308871c000fc000000000000000f0780300000fff70000ccce200cee6da0000000f07edb
  | 0, 2 => 0xff000000fffff00cee6dafffffff007ffc0000000000000ccfff00ceffff000001cf77803fff03e3f8ff1fcccfe00cee6da
  | 0, 3 => 0xfcfff77fff00000ffffffff0000000cee6daff000ffff800000000ff31192500000000066d8000fc1c0700e0fffff00ff8003
  | 0, 4 => 0xff0fcfffff8e3fffff00ffe6db00fff00007fff000001c0078e0ffce200cee6da3331dff311925ff00000ce800000000000066d8
  | 0, 5 => 0xf0f00e0f87f03fffffffff8000ff00000000000cc0001cff8000fffff00ce8000000fc1c0078e00f0ff1f0780fcccce200cee6da
  | 0, 6 => 0xfffff1cf778e3ff000fffffffc000fc1cf70000000fc1cf778e3ff000ff00000000000ff00000000000ff001924000fc00000000
  | 0, 7 => 0xf0f00fff87ffffffffe0f87f03cccfe1cfffefbfff00ffffff03ffce2ffffe6da000fc00f07803fffff000066d833000ff310000
  | 0, 8 => 0xfcfe2e0feffdbccce2ffcefffef0ffcfcff7fe3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5052448f07803cc08025cea248ff090ffffaa48555fc5cf778e3aaa4bff5afffcdc5a46dfefa4b550905cf72840fffff92a555b7
  | 0, 1 => 0xfffb4fafd7f03f0f24e8f87f03aaa03a308871cfffff92a555b7555b458f57803ff090ffffaa48ccce225cee6dad8d666dfafedb
  | 0, 2 => 0xaa000ff5aaa48fffffb7eff7fffffffffffffffaaa4b920055b4ccfef25cef7ff555b45cf77843faf27ebf8ff1fdddfe35eff6fb
  | 0, 3 => 0xfffffffffffff000006d5aaa4800000254aa248ffadbfffffffc0000048100800aaa4bb74af7fc050d8140700e0555b400a50003
  | 0, 4 => 0xff5fcfffffaebdddf625efe6db00f6f000055b7000485c5278e0ffcf2b7efe6da3331dda311925ff090b7efa24888842254ae6d8
  | 0, 5 => 0xfaf6ffaf87fb7fffffffffffffff09092a50000dd0907dffaa48fffffb7eff7ff555fc5cf778e30f0db170780fceeeebb7cef7fe
  | 0, 6 => 0xfffffdef77df7ffadbfffffffc555fc5cf778e3fffffdef77df7ff090ffffaa48aaa4bff5afffc22209da101924555fc10a550a3
  | 0, 7 => 0xfaf6ffffaffffffffffafd7fb7dddfe7dfffefbfffb4ffffff4bffcf2ffffeeda555fc58f578a3fffffb7eff7ff33010da310800
  | 0, 8 => 0xfcfe6edfeffdbeeeebffdefffef5ffcfcff7fe3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 67 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 67 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 67 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 67 then wireAt i else 0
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
  | 6 => 38
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5f6603ddbf610c9ebedbd8510ec4a942ee7ff289fe1bfe3c0dd49ed18c88860fec813717cb7418282b73a2bf3b726baddb25c2fa7a7844403a49d477da2653074a1ead3cd9d85a9547af90c4c7763797b68190a0766c2c4d164bfc8916390cb3c60f6a6643b0fcc9428dd7b47235584151b88201e1b195de4178a9df516ac5a98164fe4561001225c0b9f7cc507fbd8f5051ab81e
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e6ab989b5c85e85c637ec2570e6502e0db200bb9b715eddc02
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x438d6818
  | 6, 1 => 0x30
  | 7, 0 => 0x37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 32, 40)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 40), (9, 41), (12, 44), (12, 76), (13, 45), (13, 77), (16, 80), (17, 49), (17, 81), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 40), (33, 41), (33, 49), (36, 44), (37, 45), (37, 53), (48, 49), (48, 56), (48, 112), (52, 53), (52, 60), (52, 116), (64, 80), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 33, 36, 37, 37, 48, 48, 48, 52, 52, 52, 64, 65, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [40, 41, 44, 76, 45, 77, 80, 49, 81, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 40, 41, 49, 44, 45, 53, 49, 56, 112, 53, 60, 116, 80, 81, 76, 84, 77, 85, 76, 88, 104, 77, 89, 105, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [111176458446897, 111176106125388]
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
  | 0, 0 => 0xff000fff0000000000fc0fffc000fc0000ff03ff003ce38f0e3ccce32036ccdb2fffff00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff900fff55497aa4abfe4fffc055fd449bff03ff027ce38f0e3ccce32276ccdb2fffff900aab68
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(6, 70), (8, 40), (10, 42), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 40), (34, 42), (34, 98), (36, 44), (38, 46), (38, 54), (38, 102), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 80), (66, 70), (66, 82), (66, 98), (68, 70), (68, 76), (68, 84), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 16, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 38, 38, 38, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 66, 66, 68, 68, 68, 72, 72, 72, 74, 74, 74, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [70, 40, 42, 44, 76, 46, 78, 80, 82, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 40, 42, 98, 44, 46, 54, 102, 56, 112, 54, 58, 114, 54, 60, 116, 80, 70, 82, 98, 70, 76, 84, 76, 88, 104, 78, 90, 106, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [81527577782370, 57339495731254, 55105676519478, 81493551894604, 110080653928524, 110269832768076, 110080855910476, 110080887771206]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 58
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x85d99737
  | 6, 0 => 0xfdfd1678f76ec4ddef1d8f74ede55015e5cf5fe0e367c639e34912d9e0379701d53f521ed37497c9cf097fc5cbfa0de6c9dcc0d1bf1ea4f5b9965a73b8444e32b6213bcdaffe837badb1ba19abe7c392a61d5513a419e32197485f9595b1f37290c14e078d5c9d228870eb768329b9df78a8109f7829dace77c76deb74da41bc6fb17db66806fd8b653b719e646b093c5de9309559c88df75204903b4d2160bd4900c2cb447971ea3ffaa2fb3fbeb21a365b98902f2285752e716b0e2e62305c2cc3c19829bc494725ff5e98233de51b20b6c2f51c041e2e10878fbf0bd32a630794ed700114de3f
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a389f0900429eb586be9ea5623e9629d1cc91edaff88ed503768afe4f4e8a8e20287d93125077c76deb7435522363fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c48407e18383b20f4e134e3af232faee1db2ebb9d35183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000055550000555500005555000055550000aa88aa8800000000aa88aa880000000154015401540154015401540154015402820282028202820282028202820282055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000111111111111111111110000111100002aaa80002aaa80002828000028280000555500005555000055550000000000000000000000000000aaaaaaaaaaaaaaab555555540000000155555554000000008888888888888888888888888888888d5555555555555555555555500000000
  | 0, 2 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa015511551155115511551155115511551028282828282828282828282828282828000000055555555000000005555555588888888808080808888888880808081555555554141414155555554000000000002aaa80002aaa80002aaa80002aaad5555555555555555555000055550000
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a00000000155554141555541414141414141414142aaaa2222aaaa2222aaaa2222aaaa22244440000444400004444000044440000a0a0a0a0a0a0a0a0808080808080808155540001555400011110000111100000008800880088008800880088008800880550055005500550055005500550055
  | 0, 4 => 0xa0a0a0a0a0a0a0a0a0a00000a0a0000155555555414141415555555541414142828282800000000282828280000000044444444444444444444444400000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002aaaaaaaa22222222aaaaaaaa222222244444444000000004444444400000000
  | 0, 5 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a901010101010101010101010101010102aaaaaaaaaaa80002aaaaaaaaaaa800055550000000000005555000000000000aa22aa22aa22aa22aa22aa22aa22aa2311111111111111110101010101010102aaaaaaaaaaa80002aaaaaaa8000000055555555505050505050505050505050
  | 0, 6 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155551111555511111111111111111112aa22aa22aa22aa22a802a802a802a8055555555555555555500550055005500aaaaaaaaaaaaaaaa888888888888888911111111111111100000000000000002aaaaaaaaaaaaaaaa82828282828282850505050505050500000000000000000
  | 0, 7 => 0x2aaaaaaaaa802a802aaaaaaaaa802a8055505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x284582540628408764061021c950062ca10719862845c71806284582040610219550062840874c0648408718062ca087191629008718f628408738062821cd180628c08718062ca1021c962040871856
  | 6, 0, 1 => 0x28408954069840a5180628408790062a30a218061021c650068440878006103087180628409f1806296087440628409e1806107198500629d087700608719150062840866c062ca1021c662821c66806
  | 6, 0, 2 => 0x2840b11b062840afb80628408654062ca11608762841c960062840811806b6c087180628419560062821c944062c40871946284ac21c062821954406284087a806a4408718062840a818062840a71806
  | 6, 0, 3 => 0x2ca1021956284087d8062821c6440611608750061160c21c06284d4718062845b41c06284087cf2628719844062840872406
  | 7, 0, 0 => 0x284e021c601ca40408718072b71021c601ca1021c624072840871ae01c02ca1021c662a31021c601ca102bc7180728408719101e1284087180720a1021c601ca1021c603272840871a001ca11608718072840b11c601c02840871806
  | 7, 0, 1 => 0x284087cc601ca1021c6500700a102195018b284087180728408719c01ca1021c60057284d021c601ca1021c600f7e4a1021c601e62840871807284b021c601ca744087180700a116087018a1021e51807284087180c1c01021c65006
  | 7, 0, 2 => 0x28408719501c02841c6600600a08719101ad284087180700a1021c9018a1021e21807
  | 8, 0, 0 => 0x2840871806
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe00e1c1e3c39e40e070e76ccd65fc00000000000000007f80fff800000039d8000000fc00000ff07e0000001c3c31e7ffff800000000
  | 0, 1 => 0xe070e00ccd0000001c003c380000007f800000000001ffffffffff0007fff00000fc7e3c624cca6bffffffff00000
  | 0, 2 => 0x3f000003fc1f80fc70e76ffd7f1ff1e3e1c3c6180fff8000fffff0000039db03187f0387fff00000ffffe01fc001ffffffff80fff80
  | 0, 3 => 0xe00e1c1e00000380387078f0e790381dffdbfff9400000e00ccd00e00e001c30318400000e00ccd00fc0e3c62400a03f03fffff00f81
  | 0, 4 => 0xe00e1c003c3803f0387ffff0e79e0001c1e0000000e070e7600000e00e1ffe3fffe400007000f0e00ff81dffff3359400000e7600000
  | 0, 5 => 0xe38fdf9fbf3df400000070c0c61fc001ffffffe0000007f8000000fffe3c627fcbf80e070070c0c61fc001fffc00003f0387078f0e79
  | 0, 6 => 0x3f01fe03ffff80e070e76ccd6503f1c0003fc1fbffff8000ff07effffe39db335940e07000000000fffffc1e3c39e78038000000000
  | 0, 7 => 0xfff01fffffc1fb8ff87078ffe7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe09e5c9e3c39e49e0f1e76ccd65fe41125100000244a2ffa0fff806e410fbfd550b92fd0249bff07e60964c9e3c31e7ffffc944aabd1
  | 0, 1 => 0x9128b2402aae009e0f1e64ccd419128bec83ebe0244a2ffa0fff8000000daed550bbf9047fff5542ed87c38624cca6bfffffffffffff
  | 0, 2 => 0xdbfcbb66ffeff9bfdf3effffd7f1f61a361c3c61806fb8000aabd12683479db13197fb7d7ffff5e7f6ed74017c001ffffffffe4fffd1
  | 0, 3 => 0xe09e5c9e3c39e7c6fbfb78faff9b7abfffdbfff9404021e20ccd00e09e549c3839c644a2df20eef8090083040000a02d02fdb6400f81
  | 0, 4 => 0xe09e5c983c3947fb7d7ffff5e7fe0001c9e1410a09e0f1e76ccd65f1befffe3fffe600207220f0e00ffc3dffff775bc98041e7644424
  | 0, 5 => 0xe79fdf9fbf3df482091270c0c61ff69bffffffeba40007fa055400dbfc3966ffcbf89e0f1a74c8d61ff69bffffffebbfb7d7b7cf0e79
  | 0, 6 => 0xdbfcbfeefffffadeafdf76eefe56ff7cb37ffe5ffffffeddfffbfffffff7ddbbbfd49e0f084488941fffffedf3ebfe782794040a0a51
  | 0, 7 => 0xfff51fffffd1fbaff976fbffe7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
  | 6 => 13
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef0d81135ed991790ae5a0ed78afe4f4e721a0e6b712011f8556cd20e47d0e34d449e8a5c321fc6b11f376cbd14e06d24
  | 7, 0 => 0xa95904f9a6db65156b3ea2112cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 40), (9, 41), (10, 42), (11, 43), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 40), (33, 41), (33, 49), (34, 42), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (37, 45), (37, 53), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (48, 49), (48, 56), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (52, 53), (52, 54), (52, 60), (52, 116), (64, 80), (65, 81), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 76), (68, 84), (69, 71), (69, 77), (69, 85), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 35, 35, 35, 36, 37, 37, 38, 38, 38, 39, 39, 39, 48, 48, 48, 50, 50, 50, 50, 52, 52, 52, 52, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [70, 71, 40, 41, 42, 43, 44, 76, 45, 77, 46, 78, 47, 79, 80, 49, 81, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 40, 41, 49, 42, 98, 43, 51, 99, 44, 45, 53, 46, 54, 102, 47, 55, 103, 49, 56, 112, 51, 54, 58, 114, 53, 54, 60, 116, 80, 81, 70, 82, 98, 71, 83, 99, 70, 76, 84, 71, 77, 85, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [111115757824076, 111176492132913, 57343807475766, 81493551899206, 76189267273804, 82631401154658, 81579267797328, 111184662505548, 38600134633521, 111184694367302, 43015361079601, 57343807467830, 82597358489676, 55410249060450, 75991514047056, 57609054013008, 80372380878416, 55144348012598, 110072080839504, 82631718228038]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 48
  | 7 => 430
  | 8 => 367
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xff80d7e5f6d71860f5d78a13e9103ec0e0cf83eedf4548b4dee900bedc5f7956db146599db0bf9ded8dcebe1d35c4658d12d4ba0ce0f6823ca401d21c959d2ddc405e489bbcafd0db1c02771af33def0adf4fb33abb0aad9a0e004369bffd4999480237093001f8391fc67489081ca508cf978fa8cdb9e198c9a33d7825b0a1e789afcba754df34270d053147009635a597a88a2594311d4538b43184a219f00373fb1ad3701c3712a816c99292b584e1f5d135a1cd5ff501ba8d355120b782c
  | 7, 0 => 0x28e7344628c575b728a985ec265d765726041914259602d1252081eb2458286723daaaca23521d5a231151c222ee679720ae5540208e22141fa8382e1df416091cf746f51c71e4881bf5e1041b61e0a31a8af6b41a523d9b191b9f8b1815c0da179f56e0175e0d3117496375165ad6cc163d2d1715e1007b14415da413cca60e1385109f1360813612373fbc11bfb92011279cb4111c0f1710d0e74110c2f50510820ec20f6354fd0f1ed3770e7de2730e3a65150b9faaee0b6c7e5f0b37ca880aef37990a8a9ccb0a35e04f0909518d089a90f1080ed28007b3f6a505b0d54a058c07d80585680904cf7e7603a2ad96037b898700e3454100bd337000086ca6
  | 7, 1 => 0x530a146a5175d9c35171bdfd4f9b58fd4e04f6154dab52544d4045134cafc42b4c83a5fa4b4d97c54afd6da54a8bac2349dd75b748ce6b28484b38dc48471d164763d512467e628845c2158345a8854c45553f8844c5664a428bfec14286ca78426a40324234e402405f465d3f3f760b3ec2225c3e9e3d9f3d306db33c766e513c1464d73af7f12a3a14a5ed39a480be38a5bb7e38087fa737ccf38237b213b037754f5e3760f95236c2c61036269e4a3615600933f4f10c3375498132c06a0632a34f53327dfa0531d426d330ea050630e893b330e4f3ac2fa77c282f3605002ea2529b2d054bb12ce16d0d2b895bc02b2ee6b12a2a827c295b6156293bf0c2
  | 7, 2 => 0x84903546847892e4841156a2834dc40282649a20817ed13280b062337ebd748f7e0913087ddc08ac7d0d2faf7cc9d9287c0960437b205a2c7a2dbd7278c3b67878bfda4376f25705767f722f7318b35071d4fb0671bb6861706e7105705255ab6e93a4626dd475796cfe579d6cf2899a6cc13a4b6b34f9f16931d89668825ff8683716da6782860067501ccf66fc8cd36599a71c640109626368653462fb6819614d25565ff672b95f57bf115c6f06355c34b5515beec3b25be1c1aa5bc1c96e5b2f385c5a7aa17658fc3f3e5843081a5835900e56cf2e8f56b5173b56b3e7e0563011c755e5f96d55ae46e155a24069556ef3b35506e36754adaf9554ab2a7e
  | 7, 3 => 0xac1fcc24ac1622fbaa9420a4a9f31830a84df81ca7d8b92da74ba7daa6971700a664adcfa641fffca5ecd2b1a5eb437ea4dddfcfa3f43a8ba37e9414a3248fb8a209c314a1d49452a1556f3e9fe3b1b99f73db939e4b06549e1e2fe69d12b76f9b7673659a552cae9a383f6a98dce24797258909971b8fdd96d51fb796c5f825966ea3a3965f42d896416d52957ad50393fd4e34937bc7e491d10b0191bbdcff9113a2ba90faa97290864efd9064906e90243caa8ec594d28e51afca8da333cb8d6c3d408d32f1478c1c911a8b00c48f8a3541e58972a06889517772881bae09880948ff87ef607b875bae168739ef8787104742861c2e0f85ab3a8684a63bd9
  | 7, 4 => 0xcf38cdaacefcf6b9ce30afc8cd679067cd2dcdf1cd1e72efcc57ed5fcc478247cc2a1858cbb81a26cb214f4fcb03894ccad1201bc97b1a82c8c84686c8c49cb4c6ba2a7fc61e73d1c56630fac537b917c53154c8c42598aac30144a4c2a9caabc244f79fc1dcdf04c1af5cdcc19019f2c0c99b53c033dd35bf3f0888bd8f8998bd816734bcafb1cdbc90b55bbc8c5f21bc21c0afbbd46856bbce3566bbc40b66b7d46b43b7c8b347b6a0808bb690892eb6316716b57cd63cb5582c3eb46086f6b3dd09e5b2d23b4ab2b65ccfb2b322e4b2050e1db0c05a58b08b28f8b084113bb0040d53aeb1f0d4ae34a141adbefb81ad06c62fac65e7a8ac5bd2c7ac523555
  | 7, 5 => 0xead19e9be9ecc5f3e9d6bf0ce9d2a346e954da0ae8b96856e84f7ceae8314373e74ea068e668c321e5d3c32de519b546e468f3dfe3e02e5be3d9d697e38693b2e31ab5a9e21090ece13de105e08e32fbe02ea024e01c9ac7dfc005fcdf358e02df2f56a6df0df2f6de98d7abde50faa1de096a95dd5f9754dd455094dcd9d1dedc40dd8fdc198727dbef145fdbbe72bfdb3e52f8db2d4183db2135bed9c529f5d9aee5d4d969bdaed8c02ba6d8b3a6c1d8284862d72631afd633f60ad52c3a82d4f3ebffd44bf036d411b917d39c51fed2dea27dd25b286bd202a09cd1a49f92d16d7dc2d140a754d10f5981d0298d22d02833bad008803ecff07d63cf8fac33
  | 7, 6 => 0xffb18372febaaa94fe3e28e3fd9c6aa0fcd36892fc792c06fc6db308fc67ec09fc5978d2fbc6e395faa06856fa9bb945fa2ef952fa009b7ef946e153f8b68fc1f8718d19f860be5ef7ae3510f7481018f59009adf55daa45f4dc82a0f4d3bca8f4959a9af494a606f47ba084f3a53ff6f2f19ae5f2e64f6cf2cf0fadf264f621f2536c16f2366f09f22a0267f21768ecf0b3f493efc6d38fef189e53ee0f2c2aedbdd211ed970bf3ed4a3ecaec1a55b1ec0c0acfeb477ce2
  | 8, 0 => 0x34ee810e3415ef493380ffa7333debc030f8a76830ef0df92ecb0af82e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d85324f2d5db3a82d121e5d2c54b4db2b61d0852b1fd4852a23fcd82a134ad929cf964b28d33cda28c93b4a27b71d7426c7b7642617efd52603f20d24582c8423d66c0120e98c7920e76f1520d53b2f2073dbac1f1de2f31cf51ab41a69146e19cec221191da05117beeb92179e925315ecdf7b1526407d14e4c638143b447a13e03d4013d5d67113b0aa6913741cbf12afea6011a74fbc1134d98b10cf47f7100ddd370f6354fd0dadfa5a0c3965cf0bfe0a830b0609310a944c7d0a7c280e04e2615e02c61e3b0207384501203cb5
  | 8, 1 => 0x616e6cfb61437d3a60de9ed75ffebdc45f42f66a5e76f40d5e46c38d5df314645d220a4f5cf92bd15cd9d4965c5e68305c2d31435c09abb45b104e755b03cc9f5ad63cb15abc8ed05a3189ca5a04d7e258afec955843cc14582b812f56cab36253f686ff52f4ce4052c743405288adbf51e8ca484fd860234c976bcf4a80849f48c49ed048262bfc479eb2bf479b573f4763d5124747e7a84729fcca4719203d46a7880d467d24f3451cc42c451c491b44a1f912431145a441bedf3841a5e610416b83fa4129e34b404bf1993ee651823e70b6583d4090303ab90383394fb8b438b59803379bce513758d8c136703f8936650291360b263135d682b234f24128
  | 8, 2 => 0x863e8dca8494356b845f52cd834f78638335bccb82bdd06b80f8674380761e00805cdfa17eb1fcf27e439ce07e29734e7cc55b347b6994847b34b1e67a915ed17a7d51517a4f0517796de2c778bbf1df789c2ad678684b4e781bbe887761408c76f5200b75ae762f757993917546e97a7432ac4a73d6544573c806ee739aba4d72f0848b7261ed79723112c2712eded3712e11c771246430709f29e06ddf9bf86dc9ac696ca5b7746c7230226c6fb5386be59fe46ba28d866b6945db6aef6af06aad1ab56990f250698745fb6810f87c6633c4bb65a0717365386bc5650d0185648b31c7640b0b2163e72fb762fb681962e4a82461da8d7c61c4ca09619d587e
  | 8, 3 => 0xb2eae545b1835a13b12b8a76b0def860b0ba412eaf3dcd76ae42d19aac4113c9aba72f48ab5143c1aaab0016aa8f5ebaa9dcb0daa9167427a90a9eb1a87d0737a7b45779a7451c10a6132c8fa4dddfcfa3bc95ada2856c09a1f93924a0580e3a9fdffdca9e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4346a79c702a6a9c5450049ac5a49b9a24df759a1f04419a1ae87b99e605dd99563c299953801d9856c76d973ed5bb971576b396207c389579d74f95244d06925f47ca924c0e4490ca03d58fd5b8278f76f72b8f0439188e51afca8d7050208cf5db518ca08ee28bf9ac1f8bf8ef468bd5dd3d8a4c21108a31c075890870db873abcfc869920c3
  | 8, 4 => 0xdf7e4a35deea97d0dde4342cdd2676c2db9cc1d4db1011a3da67937ed9d02d79d92f797bd90dbaecd76b586dd7575791d744e4e4d64c5e49d5a17579d56e1b5dd4f48d21d4950c5cd46d5c29d2ef3c3dd2e7ae7fd170931fd134612bd1300d07d0a58c92cee4c0d7cdfdc547cb9ed109cb56f0a8cb10881bca6f605dca247a61c9a9074bc963e4c0c95ae30ec93813c2c88e04d1c8056c20c78ef939c749d4ecc665ab70c6160ec4c4fea445c4c3a943c3a8c66bc25b793ec24ca125c24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c1162fb5be9151c1bceb6dddbca76cc7ba7e2584b94a71c2b8a6039ab7f3667ab7304f88b6e81122b3a73663b30751c1
  | 8, 5 => 0xfeda9194feb4916afe2600bafdf39789fdcbb131fd6648a9fcfd74c7fc53be82fc519ce6fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb615ed6faea3f8cfa3b72c5f8213c27f6775773f5fca222f589f083f4e5aef1f43ab31cf2d80fa1f0ca0198f09436ceef8f5aa1ef56e089ef463ff4eee682d4ee43f5cfed4cb68ce945017fe81538b7e7a23e5ee7919837e6c9add1e6b6c017e65117a9e60659a2e548998ee5439b84e4fa4eb6e3e7eb29e231d891e19a597cdffc3c88
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784cd3d5fe9cd087d4bc56e85b2c2f82f95b398956eac905a35aa83b7faaa179779904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe83f2081f130be63352efa4227227957f71b37b02519d93785120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffaaff00ffffff00ffaaff00ffffff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xffffff00ffffff00ffaaff00ffaaff00fffff0f0fffff0f0fafaf0f0fafaf0f0f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0aaaaa0a0aaaaa0a0ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000aaaa0000aaaa0000ffccffccffccffccff00ff00ff00ff00
  | 0, 2 => 0xffffffffffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff0f0fffff0f00000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffff000000000000ffff0000ffff00000000ffff0000ffffffff0000ffff0000eeee0000eeee0000cccccccccccccccc8888888888888888
  | 0, 3 => 0xff000000ff005500ff005500ff33333333333333333333333333333333cccc3333cccc3333cccc3333cccc3333ffff0000ffff0000fafa0000fafa0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffff00ff00ff00ffaaff00ff00ff000000ffffffff00000000ffffffff0000ffffccccffffcccceeeecccceeeecccc
  | 0, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c00000000000000000ffffffffffffffffffffccccffffcccc0000000000000000ffffff00ffaaff00ffaaff00ffaaff00ffeaff00ffeaff00ffeaff00ffeaff00fffaff00fffaff00ffaaff00ffaaff00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 5 => 0xffff0000ffff0000eaea0000eaea0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccc33333333cccccccc33333333ffffffccffffffccffeeffccffeeffcccccccccccccccccc3333333333333333ffffffffffffffffeaeaeaea00000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fffffffff0f0f0f0ffffffff00000000
  | 0, 6 => 0xcccccccccccccccccccc0000cccc0000ffffffffffff0000ffffffff00000000ffffffffffffffffffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00cccc0000cccc0000cccc0000cccc0000ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccccccccccccccc8888cccc8888
  | 0, 7 => 0xffeeff00ffeeff00ffaaff00ffaaff000000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffcfcfffffcfc00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xfffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000aaaaffff00000000aaaaffff00000000
  | 0, 9 => 0xaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaffffaaaaffffaaaaffffaaaafffffffffffff0f0f0f0fafafafaf0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 10 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0000ffff00000000ffffffff00000000ffffccccffffccccccccccccccccccccfffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000cccccccccccccccccccccccc88888888
  | 0, 11 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000aaaaaaaa00000000fffffffff0f0f0f00000000000000000
  | 0, 12 => 0xffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ff00ff00ffffff00ff00ff00ffffff0000000000fffffffffffffffffffffffffffffffffffff0f00000000000000000ffff0000ffff00000000000000000000cccccccccccccccccccccccc00000000
  | 0, 13 => 0x333333333333333330303030303030300f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffccffffffccffccffccffccffccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 0, 14 => 0xf0f0f0f00000000ffffffff000000000000ffff00000000ffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaafffffffffffffafa0000fafa0000aaaa0000aaaa0000fffffffffafafafaaaaaaaaaaaaaaaaafffffffffffff0f0ffffffff00000000
  | 0, 15 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f0fafafafafafafafaaaaaaaaaaaaaaaaa0000555500005555555555555555555503030303030303030303030303030303ccccccccccccccccccccffffccccfffff3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
  | 1, 0 => 0x33330000333300003333000033330000000055555555555555555555555500000000ffffffff55555555ffffffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 1 => 0xffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaeeee0000eeee0000aaaa0000aaaa0000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000f0f00000ffff0000aaaa0000aaaa0000aaaa0000
  | 1, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffff00000000000000003333333333333333cccccccccccccccc0000000000000000ffffffffffff0000aaaaaaaaaaaa0000cfcfcccccfcfcccccfcfcccccfcfccccff00ff00ffccffccff00ff00ffccffccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 3 => 0xffff000000000000ffff000000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e03333333333333333333300003333000000000f0f00000f0f00000f0f00000f0f11111111111111115555555555555555aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 1, 4 => 0xffffffff00000000f0f0f0f000000000ffffffccffffffccff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000eeeeeeee00000000aaaaaaaa0000000000003333000033333333333333333333
  | 1, 5 => 0x5050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fffffffffccccccccaaaaaaaa88888888f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000
  | 1, 6 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa0000000000000000555555550000000000000f0f00000f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff
  | 1, 7 => 0xffff0000ffff0000f0f00000f0f00000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0cccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0caaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 1, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfcfcfcfcfc0000000000000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 1, 9 => 0xeaeaeaea00000000eaeaeaea00000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ff00ffffffff003300330033003300ff00ff00ff00ffffffffffffffffffeaeaeaeaeaeaeaeac0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0cccccccccccccccccfcfcfcfcfcfcfcffafafafa00000000aaaaaaaa00000000
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff1515151515151515151515151515151500000000000000005555000055550000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 1, 11 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0fffffffffffff000000000000000000000000ffff0000ffffffffffffffffffffc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0ccccc0c0ccccc0c0ccccc0c0cccc000000ff000000ff00ff00ff00ff00fffffffffffffffffffafafafafafafafa
  | 1, 12 => 0x333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000
  | 1, 13 => 0xfefefefefefefefeaaaaaaaaaaaaaaaaffff000000000000aaaa0000000000000000ffff0000ffff0000ffff00000000f0f0f0f0ffffffff00000000ffffffff0000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffeaea0000eaea0000eaea0000eaea0000ffffffffffffffffffffaaaaffffaaaa
  | 1, 14 => 0x33333333303030303333333330303030ffff0000ffffffff00000000ffffffffccccccccccccccccc8c8c8c8c8c8c8c8ff00ff00ff0fff0fff00ff00ff0fff0fffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffffffaaffffffaaffaaffaaffaaffaafffffffffffffffff0f0f0f000000000
  | 1, 15 => 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffccccccccc0c0c0c0cccccccc00000000f0f0f0f00000f0f0f0f0f0f00000f0f0ffeeffeeffeeffeeffaaffaaffaaffaa
  | 2, 0 => 0x33333333000000003333333300000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000ffff0000ffff0000ffff0000aaaa0000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 2, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff000033330000333300003333000033330000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 2, 2 => 0xffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfccccc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0
  | 2, 3 => 0xfffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffff00000000cccccccc00000000333333333333333300000000000000000f0f00000f0f00000f0f00000f0f0000
  | 2, 4 => 0xfffffffffffffffffffff0f0fffff0f0ffffffff00000000ffff000000000000ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fcfcfcfc00000000fcfcfcfc00000000
  | 2, 5 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000ffffffffffffffffffffffffffff0000
  | 2, 6 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1416020e81800c000282c38010d801800050206804010030001602008183200600014080b0706000c000b81016020081980a040585802000ab800080b0a0040c00600014260b0100412c000282c040103049800050580822100030000a04078380200600014160d0083000c000282c14010480180005020200e060030000a040180802006
  | 6, 0, 1 => 0x1016021681800c0002810580f01001800050202c040615b014080b010a80200700014080b1481800c0014010162703001800050202c4e060ab0004c050203c0401600014080b038184ac0002810480200801800050208c04010030000a0411008020060001416210081800c001002c0401030018000502008021f0030000a04078083c006
  | 6, 0, 2 => 0x101e02008ec00c00028107e0200801800051f02c04010330000a040780830006000141e02008f400c000202c0401030f18000401808023b0030000a04058e80c39600014080f008e000c000282c043704801800361a8d004010330000a0b010cc6400600014080b0081862c000282c04300480180005058085e010030000a0b1700412006
  | 7, 0, 0 => 0x14080b01004a2007000141602009187a0070001416060f0e07a00700014080b011409000700014080b010049e00700138080b269300c007000980a040592c02067000980a0405808024a700014080b248049000700014080b010048e00700014080b009187000702810160d0081800158000980a04058040e06700014080b228183c4470010c840b010040c41700014080b0100480007
  | 7, 0, 1 => 0x1016020096c7600700014080b240787000700014165a1d0187a00700014080b0700490007000d81602008187a00700014080b24804b200700014080b228040c5870010c080b258040c41700014080b0095c7000700014080b011540c00700158080b010040c007000d8080b011540c007000980a0405950020670001016022981876007000d8080b008187000700014080b011480c007
  | 7, 0, 2 => 0x14080b05004900070018c8604058080206700138164d008187a00700014080b2d0e89000700014080b010040c627000d8080b0100490007000141602240787a00700014260b010040c617000980a0405808c00670002c0401250f4760070010c080b2a0040c4170001416022f818bc0070001416020095c7a00700014080b00818ba00700010165c008187600700014160a008187a007
  | 7, 0, 3 => 0x1016060f0e076007000140834010183c0070019c1602330187a007001b00a04059ac020670010c080b010183c41700014080b050dc0c00700138080b26804900070010c080b2a0040c007000980a0b00818703d700014086a1a0080c00700014166900818d00070019c080b33018700070010c080b011800c4170001416020b0047a00700014080b328183c007000140864010040c007
  | 7, 0, 4 => 0xa04078080200600010160a00818760070019c080b0119890007000141602138187a00700010165a1d01876007001c0080b010040c00700014080b01018de007000146a0b010183c6170002c04060f0f476007000980a04058049038700014080b228040c15700014080b00818dc00700014080b138187000700014080b2e004b600700014080b011b40c2570001016020091876007
  | 7, 0, 5 => 0x14080b1d018f400700014080b011e40c00700014080b0109c9000700014080b3c0183c00700010160200818ee00700010160200818ec0070001016022407876007000a0080b228040c00700014080b009d470007000140813058080248700014840b008187000700014080b01004e800700014080b01004e600700014080b01004e400700014080b01004e2007000980a0b01004903d7
  | 7, 0, 6 => 0x14080b2e0040c007000d8080b2e0040c007000d8080b01004b600700014840b0100490007002041602008190000700014080b009287000700098080b00818703b700014080b011fc3c007000980a041a0080206700014080b00818fc00700014fa0b06804900070001016020b0047600700014080b0114c0c00700014080b011f03c007000141602009d47a00700014080b01004f6007
  | 7, 0, 7 => 0x141654008187a00700014080b0081c9000700098080b01004903b7000101602138187600700015120b010040c00700014080b010243c00700014080b0100510007000141602198190e00700014164b008187a00700014080b010050c00700014080b010050a00700014160208804900070021016020081906007000150404058e80c007000141601038187a007000981602008187a3b7
  | 7, 0, 8 => 0x1081602008187600700014080b010052600700014080b4901870007000980a0405808027c7000112202008187600700014080b0100520007000151e0b010040c00700014080b300187000700014080b00a3870007001f4160d008187600700014080b258049000700014080b010051a00700014080b0100518007000141602458187a00700014080b2a00514007000146a34010040c617
  | 7, 0, 9 => 0x980a040400802067000980a040580898067000980a040580802097000101601038187600700014080b011809000700014080b3681c0c94700014080b012283c007000d8080b010040c007000141602008cc12007001380a040585802007000141645008187a447000141602300187a00700014080b2a0049000700014080b0381800947000101602009d47600700014080b010192a947
  | 7, 0, 10 => 0x980a0405808aa06700014080b010193a00700014080b011643c00700014160d0081938007000141601240e07a007000101654008187600700014080b0100536007001380a040589c0c00700014080b010053400700014080b4c8040c00700010160200a6076007000101602008192e41700010160200a587600700010164b0081876007000101602009287600700014080b2280490447
  | 7, 0, 11 => 0x140834011540c0070010c1602008187a41700014080f010041200700294080b01004b2007002900aa305808020670001408340081870007002893e0b010183c0070010c080b0081870417000101645008187644700014080b0100542007000980a0405808028a7000a0080b010183c00700014080b01019400070001016023001876007000153e0b010041200700014080b4f00490007
  | 7, 0, 12 => 0xd8840b010040c007000980a04058086e0670001016ac0081876007000146a0b011540c6170001016ab008187600700014080b010046400700014080b550040c00700015520b012a00c00700138080b538040c007000146a0b00818706170002c02061c0f476007000146802008187a0070001408a6010040c0070010c080b01005144170010c080b010040c5870001016022b87876007
  | 7, 0, 13 => 0x985004058080206700014080b0116c3c0070002c0401240f47600700014160200acc7a00700014080b590040c007000141602008196200700015600b010040c00700014080b010055e007000980aa9058086606700010164d008195c007000101601240e0760070001408340100490007000980a04058080259700014080b010055a00700014840b010040c0070010c080b0100490417
  | 7, 0, 14 => 0x10160200ae87600700014080b008197200700014080f010049000700014080b010052c007000146a0b010dc0c61700098080b01004ae3b700010160200ae076007000141602009f07a00700014160200adc7a00700099449f0580802067000141602250787a00700014080b010056c00700014080b008196a00700014080b2e0183c007000146a0b010049061700014080b0100568007
  | 7, 0, 15 => 0x141602008247a00700014080b011183c00700014160200b047a0070001416c0008187a00700014fa0b5f8040c00700014080b2a2f80c007000140808008187000700014080b260187000700014080b00824700070010c080b01004b200700014080b012f40c007000106802008187600700014080b2a0040c00700014160200af07a00700014080b010057600700014161c0100490007
  | 7, 1, 0 => 0x980a0b01004943d700014080b638049000700014080b1d01800c67000d8080b010183c00700014160200b147a007000980a04059700206700014080b012480c007000140808011b40c007000980a0405808025b700010160200b1076007000141602009007a00700014080b010051c007000141002008187a0070001016020081986c27000d416020081876617000141602260187a007
  | 7, 1, 1 => 0x138080b268183c00700014080b0132c020070001408342e0040c007000141601650187a00700014080b00a287000700014083401004b600700014fa040585802007000101602009f07600700014080b2a8187000700014080b0115c3c00700014080b013240c00700014080b0100590007000140808010049000700014080b011309000700014080b050183c00700014080b0106012007
  | 7, 1, 2 => 0x14080b01154900070001016026a019a6007000980a04058183c38700014080b01005a400700014080b01005a200700010160200b4076007000146a0b2e0040c61700014080b0133c02007000146a0b01004b661700014160200a287a007000146a0b010041200700014080b01338200070001408cd010040c007000140802008199800700014080b560040c0070001416022a8187a007
  | 7, 1, 3 => 0x14080b0096470007000980a04058280206700014080b010c090007000980a04059687406700014080b6b8040c00700014080b01005ac007000986c04058080206700014080b1b8187000700014fa040589c0c0070001010020081876007000980a0b010183c3d70001016022601876007000101602008247600700014080b170049000700014840b258040c00700014080b01005aa007
  | 7, 1, 4 => 0x141602009647a007000980a0405808901e70010c080b010040cdd7003700a350580802067000155204058082c0070001016016d818760070001416021b8187a00700014080b0106090007000980a04058080257700014080b01005700070001416026d0187a00700014080200819b200700015520b198187000700014080b2289c0c44700014080b328040c00700014080b6c00436007
  | 7, 1, 5 => 0x1016022a8187600700014080b01019c0007000141602368187a947000980a04058082c017000a01602008187a00700014080b010dc9000700014080b01005be00700014080b00819bc4470001416020680412007002893e0b008187000700014fa0b068183c00700014840b011800c007000d80834010040c007000989c04059340206700014080b368187094700014080b0100574007
  | 7, 1, 6 => 0x2c04012b8f47600700015d00b0100412007000146a0b050040c61700010160200a287600700010160233019ce007003980a0405809ca0670001016e400819c6007000d93e0b010040c00700288840b010040c00700015520b010cc90007000d86a0b010040c61700014080b01005c400700014840b010183c0070001016012b8e07600700014080b708040c0070281016011d01800158
  | 7, 1, 7 => 0x10c802008187600700014080b3c0040c00700014080b038183c00700098080b010183c3b700010160200819d800700014080b259800c007002893e0b010049000700014080b138180044700014080b010056600700288160200819d600700014160200819d461700014080b011b490947000a0080b010049000700014080b010041800700098ce0405808cc06700014080b013a402007
  | 7, 1, 8 => 0x14080b01004fe007000980a7d058340206700014080b013cc0c0070001408f2010040c00700014080b01154b60070001408f11a008020070001016021b8187600700138080b780040c00700014080b0096c7000700014080b258183c00700014080b01005de00700014080b01005dc00700014080b010056e007000980a04058084e06700014080b011283c00700014160200819da007
  | 7, 1, 9 => 0x1408f8040080200700014080b01019ee00700010160200819ec007000980a040580802757000980a42058080206700014080b01005a000700014165c008187a00700014080b013d4900070001408f4010040c0070001416020096c7a00700014080b2a0183c007002a41602198187600700014080b07004120070001016020096476007000141601250e07a00700014080b2e1540c007
  | 7, 1, 10 => 0x16040b010049000700014080b2e0049000700014080b010040c3970001416020081a0300700014080b01005fe007003f9fa04058080206700014080b01005f800700014080b01005820070027c160200819f600700014080b600040c00700010160236818769470001552040581c0c007000a0080b013e80c0070001416f9008187a007
  | 8, 0, 0 => 0x28113e0b010183c008028101704010040c00873014080b010040c00802810160200819d400827014080b068040c00800014080b011540c00702810160200c0c0c008028d4080b050040c0080202c0401030ec009480282c0401030f50600802aa4080b010cc0c00802810160200aa00c008029f4080b0100490008028101602008190e0080281016026a0040c0080281016020081986008
  | 8, 0, 1 => 0x28101602830040c0080281016020081a0a008000980a04058080c1e73e810160200818760080282cd202008187a0080281016020081a020080282c0401030f4004480281016020081800dd813014080b010040c38833814080b010183c008028101602008195c0080202c044d00818760081310c0a040580802068510113e0b010040c00800014080b010051400713014080b0100466068
  | 8, 0, 2 => 0x520980a04058080206802810160200819ce0081b014080b010040c008510141602008187a00802c28080b010040c0080281016022a8040c008028101709010040c00800015520b010cc0c00700014080b01004b200702810160200c200c00813015fa04058080206851014080b008187000800014080b010dc0c00702810160200920004480281016020081a0e00836014080b010040c008
  | 8, 0, 3 => 0x1016020095c760070282cb402008187a0081301408a3058080206851014080b0100490008002893e0b010040c00785814080b010040c0081319c0a040580802068028101602030780061802810165a00818700087f014080b010040c00800014080b011b40c9470281016450109c0c00802aa4080b010183c008028101602009287a008000a0080b010040c00713014089f0580802068
  | 8, 0, 4 => 0x27014080b010183c008028101602008192e0080281016020307a1a00852814080b0100490008130141602008187a00802810165a010049000802810160200818002580202c0401030ed0000813014080b0081870008028101602008193800802810160200819bc0080202c0401030ec0044813014080b010040c1e813014080b011ac0206802810170c010040c00827014080b268040c008
  | 8, 0, 5 => 0x510101602008187600813014080b010040c618028101602030787600813014080b010049000800014080b2e0040c00702810160200819f60081301552040580802068028101601030e21e00800014080b01004b600702c38080b010040c008029f4080b008e80c008028101654010040c008028101602030787a00802810260b010040c0080281016025f8040c00833814080b011980c008
  | 8, 0, 6 => 0x2810165400818004180282c0401030e07a008028d4080b010183c00802aa4080b011980c008218141602008187a0080282c0401198187a008029f4080b228040c00802812220b010040c008028106802008180061821814080b00818700080202cb402008187600802810160119818700080282c045f008187a00888014080b010040c0080282c0401030f4d0008000141602009287a007
  | 8, 0, 7 => 0x28101602008cc9000813014080b010040c3b889814080b010040c00831814080b010040c008028101712010040c008028101645010183c00813014080b010040c3d802810160200818f40081301016020081876008028101602008192a008028101602008190600800014080b010048c00702aa4080b010e80c00800014080b0307870007131380a04058080206802a7c16020081800618
  | 8, 0, 8 => 0x2a08080b010040c0080281016020307800418028101601030e00115800014080b01004ae0070202c0401030ec00c2800014080b050040c00702810166d0081c0c00813014080b010047406802c50080b010040c00800014080b2d0e80c0070281016020092070008000d8080b010040c00713014080b01004cc06821814080b0100490008000141602030787a007028101602538040c008
  | 8, 0, 9 => 0x2810160200c5c0c00800014080b0105802007028101602068183c00802810840b010040c0082710c080b010040c00802a7c1602008187a0080281016020307a0e00833814080b008187000800138080b268040c00702810160200920120080281016020081900008028101716010040c008029f4080b068040c008028101669010040c008028113e0b008187000800014080b011203c007
  | 8, 0, 10 => 0x19c080b011980c007028113e0b01004900080202c0401030e07600802810160200c680c00813014080b01005ca06802810160200819d600813014080b228080206821810160200818760080202c04011981876008000980a04058040c387028101601030787000802810160200818011980281016450081800448130146a040580802068028101601030e230008338141602008187a008
  | 8, 0, 11 => 0x2aa4080b0081870008000980a040580802487028101602009203c008028101602009202000813014080b010040c41800014080b0109c0c0070282c0401030f4bc008000101602030787600702c74080b010040c008028101602368183c00802810171c010040c0080281016028d8040c00833814080b0100490008000980a0b010040c3d70282c0401030787a008730980a040580802068
  | 8, 0, 12 => 0x29f4080b268040c0080227c1602008187600802aa4080b011b40c00800014080b01004ea00700014840b010040c007028101720010040c0080282c0401030f40061802c7c080b010040c00802aa41602008187a00827014080b011300c00813014080b01034020680281016022a81800618360980a04058080206800014fa0b068040c007028101601030e00061802c78080b010040c008
  | 8, 0, 13 => 0x14080b010049400791014080b010040c00827014080b008187000800014080b0081c0c00700098080b010040c3b70202c040103078760080281016020081800c28218101602008180041813014080b011b4020687f0980a040580802068028101602268183c008028101602009200061802810160200920b200802aa4080b010049000802c84080b010040c0083381016020081876008
  | 8, 0, 14 => 0x282c0401330187a0080202dc80200818760080282c0401030f47600800014080b2a0040c0070281016022f8040c008028d4160200818006180281016013301870008028101601030e076008270141602008187a00800014080b258040c007028101602918040c0080202c0401030edc600821814080b010040c418028101601030e07a008029f4080b010183c0080282c0401030f401008
  | 8, 0, 15 => 0x28d4080b0081870008028124c0b010040c00800014080b228040c447028101602009989000813014080b0113402068028101602009207600800014080b011800c007028101602009207a0080202c0401030ec0061802c94080b010040c008548101602008187600802810160200818012480282c04011d0187a008420141602008187a00827014080b010049000813014080b010040c948
  | 8, 1, 0 => 0x52014080b010040c008028d4080b01004900080202c0401030f4760080281016020096c00618028101602008180115827010160200818760080282c8a02008187a00802bf4080b010040c008000141601030e07a0070281016020307800448028d41602008187a00802c9c080b010040c008028101645008187000813014fa0405808020684081016020081876008028101602008e890008
  | 8, 1, 1 => 0x2810160200a2800418000141602009207a007028101602780040c00802810160200818005880202c04011d018760080282c0401030f400418028101601030e20a0080282c0401034047a0080202c040133018760080281016450100490008028101602030780119894014080b010040c00800014080b0092070007028d4080b010040c61802810165c0081800618028101601030e000418
  | 8, 1, 2 => 0x21814840b010040c0080281016020081800c6802810172b010040c00813014080b010040c4486e014080b010040c00802812540b010040c00802ca4080b010040c00802810160200920004180282c040d008187a0080202c04d400818760080202c04010330c7600851014080b010183c0080281016020081a30008028101602009208c008028d4080b010dc0c00802811460b010040c008
  | 8, 1, 3 => 0x146a0b010040c6170002c0401030f4760071b010160200818006180282c046d008187a0080202c8a02008187600896814080b010040c0080281016e4010040c0080281016020680490008000101601030e076007000140834010040c00702810166d00818700081a8101602008187600896014080b010040c0080010c080b010040c41702810165a010183c0080202c0401030eda6008
  | 8, 1, 4 => 0x282c0401030f40094827014080b008e80c008000101602009207600702810165c010040c008028101601030e00094802a04080b010040c0080202c0401030ec00418028101602368049000802cbc080b010040c0080281016020081800158132880a04058080206821814080b258040c00802810160200818012e802ba0080b0100490008028101602670049000813014080b010183c008
  | 8, 1, 5 => 0x42014080b010040c00821814080b010183c008510153e0b010040c0080281016020092000948029f4080b00818700080282c044d008187a00821814080b011800c00814014080b010040c00898814080b010040c00802810160236818009480281016020081a1a00898014080b010040c0080202c040d008187600813014080b2d0080206800014080b01004f80070281016020081801008
  | 8, 1, 6 => 0x140808010040c007028101602268049000800014080b011300c00700014080b01004120070281016020307a680080281016d8010049000899814080b010040c00827014080b228040c008028101602009203600802810160203078700080281016020095c760080202c046d0081876008029f41602008187a00802cc8080b010040c0085110c080b010040c008
  | 9, 0, 0 => 0x13014080b010040c00802810165a010040c00851014080b010040c0080281016020081800448029f4080b010040c008028101602268040c00802810160200818009480001016020081876007028101602368040c008028101602068040c00800014080b01004900070281016020081800418000141602008187a007028101645010040c00800014080b0081870007028d4080b010040c008
  | 9, 0, 1 => 0x28101602008e80c008028101602009980c0080281016020081876008028101602008187a00827014080b010040c008028101602008180061802aa4080b010040c008000980a040580802067028101602008183c00833814080b010040c008028113e0b010040c00800014080b010183c007028101602008187000821814080b010040c008028101602008cc0c008
  | 10, 0, 0 => 0x14080b010040c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc0000fc00007e003c003c01e01f1c71c71c40038dcd99999b6ccabffc000000fffffff000000000000000000007ff00007ffffffc000000fff00000000003fffffffffe7e00007e01e03fe01fe01fc0ff0c003f000fc0f1f8f8f0f0f1c7867fffffffff800000000000000000
  | 0, 1 => 0xfff00000000003ffff36dffe7e00007e01e03fe01ff99ff6ff0c000000000f000000ff00fe00001f80001f80000e300666666db302000fff00000000003fffc001ffe7e00007e01e000001fe01fc000000000000000000000cccccdb0000001ffe07e00000007fff8003ffc
  | 0, 2 => 0xfffffffffffffc000000000071c71c71c4003fdcdf999fb6fcaff00003f00000000000000000001f81ffe07ff80ff80007f80fc03cffffffffffff8000000000000000000000000003fffe0000000fffc0000000000f00000fcfcfdf0000001f8007e000e070606060c3022
  | 0, 3 => 0xfff000ffffffffffc0000c92001fff81ffe07e1c0e0e1e1e1c70f33ffc0fff030f00707f0f0f1c079800000000078000007fe67fd8000fc0000fc00007180330033019810007ff80000000001fffe000fff3ffc000000001fffffffffff8000001f8007e078fc7c7e7e7efbc33
  | 0, 4 => 0xfc003f0007e003c003c01e018000000001fffffffffffffffffc003f000fc000000000000000000001ffe00000000007fffe6dbffc000fff00000000003fffff6dffe0007ff80000000001ffff9b6fff00ffffc0fff0000ffff00fe00078001fffffffff000000000003fff
  | 0, 5 => 0x3f333f6c0007e00007e01e038c01fe01fc0cc080000fff030f1f8f80f0f0e38798001ffe07e078fc7c7ffffefbfff000fc003f3c381c1c3c3c38e1e67ffffffffe003fdcc000000000000fc0fc00300ff807f00ff03f81fffe001f807ffffff80000000000
  | 0, 6 => 0xfc003f03c00003c3c3c700007ff8000001ffffffe00000000003fffffffffffe0000fffffff8000001ffe00000000007fff8003ffc00000000003c00003c3c3c700000007e001f800381c199999b6c08bf00003f000fe00ff00ff01f8078001f8007e078e070787878e3022
  | 0, 7 => 0xfff00000000003ffff36dffe7fffffffffffc0001fffffff0003fffffffff001ffff00000007fffffe00000000000007ffffffffff000ffffffc0000003ffffffffff8000000000003f001e001e00f00ff03f03ffc00000000000000000007fffe07f87f007f807f80fc03c
  | 0, 8 => 0xff8e38ff880071b9b333336d9950000000001ffc723266666493357ffffffffff01ff00ff00fe07f87f80001f80000000000000000000ffffffffffffffffc00000000000000000001ffc000000000000003ffc000000000000000000000001ffe000000000ffff80000000000
  | 0, 9 => 0xe38fffe3fc0071b9b33ff37f99f7ff8007e01ffffffffe01fc0ff0ff00000000f01ff0000000000000000000000078fc7c78007803c03fc0000fc03c07fc0000000000007ffffffffe003ffff99999b6ffffffc003f00f01ffe6ff00fe07f87fffffffff800e373666666db32a
  | 0, 10 => 0xe38ffffffc0071b9bfffffffffffff8000001ffffffe00000000000003f000fc0f1f8f8f0f0f1c7867ffe001f80780ff807f807f03fc3000fc003f03c7e3e3fffffffe198007e001f81e3f1f1fffffffffff8e0000000001c6e600000000000001f8007e078fc7c606060c3022
  | 0, 11 => 0xfffffffffc3c7ffffc3c3c71fff8007e001f8003f1f00000000f0cc0ffffc0ff0fe00ff00000000001f80001f80780ff807f807f03fc3e38e38e3880071b9b333336d9957e07e07ff9fe3fff1ffe1ff8ffcfffc000000001c6e600000000001ffe001f80000000000000000000
  | 0, 12 => 0xffffc003f3fffffffc3c3c71e1980000000001e3f1f000000000003ffc003f00f0fff07ff00fe07f86001ffe00000000007fffffffffc000fffffffffffffffffffffffffff8007e00000000000000000000000000000000000000000000000001f8007e078fc7c00000000000
  | 0, 13 => 0xfff03ffc0fc001c003c003801e001ffff81fe1fc000001fe03f0003fffffffff0f1f8f8f0f0f1c7867f80001f807fffffffffffffffff0000000003c07fc03fc03f81fe18007ff81f81e3f1f1ffffe38ffffffffffffff01ffffff00fe07ffff80001f80000ff8000000003fc3
  | 0, 14 => 0xfff03fc0000003ffffffffff8007fffffe0000001fffffffffff8e3fe38fe001c6e6cccccdb6655fffff1c7f000e373666666db32afffffffffc007ffffffffffffff8000000000000000199999b60003fff8e3fe2001c6e6cccccdb6655ffe001f807ffffff80000000000
  | 0, 15 => 0xfffe3fff8c0071b9b333336d9950007ff81fe1fc01fe01fe03f00f3f00003f00fffff00fffffffff87ff1c71ff1000e373666666db32a1c71c71c77ff8e464ccccc9266a81f81f800601c000e001e0070030003f000fc0f1fffff0f0f1c7ffff80001f80787ff807f87ff1ffc3
  | 1, 0 => 0xfff03ffc0c0001c1c00000001e60000e38e3bffc723266666493354003ffffffffe3919fffffffffffffffffffffffffff80000003ffffff0000000007fffc00000000007e07e07ff9ffffff1fffffffffcc003ffffffffe0000ffffffffffe00000000000000007ffffffc000
  | 1, 1 => 0x3ff80003c3c3c7000071fffff1fe0038dcd99999b6cca80000000000000000cccccdb0001c7ffffc7f800e37fe66666db33e000fc003f03c7e3e00000001e19ffff1c71c40038dcd99999b6cca8000000000ffe0000ff00fe000000000000000000000666666d8000
  | 1, 2 => 0x3fffffffffffffffffffe0038dcdffffffffffc000000000f0e07070f0f0e38798001f8007e000000000000000000fff00000000071b9b333336c0000007e001f81fff1f1e1ffe3ff0cc003ffc0fc0000000fffff1c7fffc71c7fff1800e37367e7e7df3ee
  | 1, 3 => 0x3ff8000000000000007e00007e00003fc01f801f80fc0fffc0fff03f0e00000f0f0e3800007fffe07f800007f8000000003c1c70071c07ff8e464ccccc9266af1c71c71c4003ffff99999b6fffff00003f00f01ff00ff00fe07f87c71ff1c7f000e3737e7e7efbf3b
  | 1, 4 => 0xfff0000003c07fc0000000000000007ff81f80000001fffe000fff3ffffffffffffffffcccccdb66540000000007fffffffffffffffff0000000003ff80003ffffffe0007ff8000001ffffffffffffff00038e0000000001c6e600000000001ffe07ff81f8703838787871c3cc
  | 1, 5 => 0x71c70077ff8e464ccccc9266a8007ff81fe000000001fe03f00f3ffff000fc001c6e6c0c0c186045f80001f80780ff807ffffffffc3000000fc03c000003fc03f81fe1fe00007e01e1ffe0ffe1ffc7ff3c003f000fcffff8f8ffffffff8660000000000780000787878e0000
  | 1, 6 => 0xfffffffffc0071b9b333336d9950000000001ffc7232000000000000ffffc0ff0fe00ff00ff01f8079ffe001f80000e37366006603302fffffffffc007ffff333336dffffff8007e01e03fe01fe01fc0ff0ffffffffff001ffffffffffffffe0000000007ff00007ffffffffff
  | 1, 7 => 0x3c000003fc03f800000000000000003f001e001e00f00c003ffc0ff0f1f8f8f0fff1ff87fff1c71ff1000fff3666666dbfebffffffffffffffffcccccc93fff80000000000000001fffffff00000ffffc0ff0f000f800f001c0061c71c71c71000e3737fffffff32a
  | 1, 8 => 0xfc0000fc03c07fc0330033019817e07e07ff80000000000000000038e3fe38fe001fefecccccdb7e77c71c71ff1000e3737fe67fdbfebfffffffffc0000003ffffffffff8007fffffe000000000000000003fff8e38e2001ffffcccccdb6655ffe001f80780ffffff807f03fc3
  | 1, 9 => 0xe380000000007fb9800000000007ffffffffe1e3fdfdf9f9fbefcec003ffc0000000000fffffffffffffe001f81fffffff80007ffc003fffffffffc007fb9bf333f6df95fe00007e00003fe01e001e00ff0c003f000fc0fff8fff0fff1ff87fff0000000000e37300000000000
  | 1, 10 => 0xfc0000fc03c07fc03ffffffffff8e38e38e3bffc023206660490350000000000ffe000033333248000001ffffff878fc7c7ffffffffff000fc003f00000003c3c3c71e19f1c7fffffe0038dcd99999b6ffff8e38e38e2001c6e6cccccdb6655c71ffffff800e373666666db32a
  | 1, 11 => 0xfffe38e3880071b9b333336d99500000000001fc01fe01fe03f00f3ffc000000000000000000000001fffffffffffffffffffffffffff000000fc00007e003fc03f81fe18007e001f8003f1f1e001e00f0cfffc003ffffffffff0000fff8007ffffffffff80fff37fe67fdbfeb
  | 1, 12 => 0x3ffc0c00000003c3c38e1e60007e001f9fffffffffffffffffc0000000000f1f8f8f0f0f1c7867f81fffffff80ff807ffffffffff000000fc000000003fc03f81fe1f1c71c71c40038dcdffffffffffff00003f00f01ffffff00fe07fffffe07ff81f87038380000000000
  | 1, 13 => 0xff8ff8fff80071b9b333336d9950000000000000000000000000003fffffffff001ffff00000000001f81ffffff80000007fffffffffffffffffffc007ffffffffffffff8000000000003fffe0000000fffc0000000000000000fcccfdb0001ffffffffffffe3737fffffff32a
  | 1, 14 => 0xfff000fc03c381c1c3c003801e00007fffffe0000001ffffffffffc003f000fc001f8e0f0c0f187846001ffe07f80000007fff80ffffc000fc003f03c7e3e3c3c3c71e198007ff80000000001fffe000fff38e3fff8e2001c6e6ffffcdb7ffdffffffffff80ff8000000000000
  | 1, 15 => 0xe38ff8e3f80071b9b333336d9957ff8000001fffffffffffffffffc000000000fffffff00000000001fffc7fff1800e3f3e66666db3ee000ffffffc00000000000001fff80000000001e3f1f000000000003f00003f00f01ff0000000007f87c71fffc7f000e3737fffe6dbffe
  | 2, 0 => 0xfff0000003c381c1c00000000007fffe001f81e3f1f1e1e1e38f0cc0fc0000000fe00ff00000000001f81f81ffe780ff807f807f03fc3fffffffffc3c7e3e000000000000000000001ffc000199999b60003fffffffff001ffff00000007ffffffffffff800000000000000000
  | 2, 1 => 0xfc003f03c003e003c00700180007e001f9ffc0001fffffff0000000000000f0e00000f0f0e38001f80001f807f8ff807ff87fe3fc3ffffc003f3ffffffc00000000000007e001f9ffff1f1e1e1e38f0cc000000000ff00000fff0ffc0001fffffffff800fc0078007803c03
  | 2, 2 => 0xfffffffffc3c00003c3c3c700000007e001f9fe3f1f1ffe1ff8f0cc0ffffc0ff000000000000000001f800000007ffff807ffffffc000ffffc003f3ffffffffffffffe19fe07e001f9fe3fff1e1e1e38f0cc000000000ffe0000f0f0f1c0001ffffffffffffffffff807f03fc3
  | 2, 3 => 0xfc00000003ffffc0000000000007fffffffffffff1f1ffffffff0cc000000000ffff8f800000000001fffffffffff8fffc7ff87fe3ff3ffffffffffc000003fc03f800007ff80000001e3f1f000000000003ffc0fff0300000000000000000000000000007f0000007f80fc000
  | 2, 4 => 0xffffffffffffffc03ffffffffe1fff8000001ffc000000000000000000000000ffff8f8fffffff8000000000000000000000000000000fc0fc0fff03c7e3e3c3c3c71e19fff8000001ffffffffe01fc00000000000000ffff800ffffffff807f800000007f8fffc00000000000
  | 2, 5 => 0xfc0000fc03ffffc03fc03f81fe1ffffe001f8000000000000000003ffc000000ffffffff0f0f1c0001ffff81ffe7fffffffff87fe3ff3fc0000fc03fc7ffe3fc03f81fe18000000001ffc0001fe01fc00003ffc000000ffe0000fffffff8001fffffffffffffffffffffffc000
  | 2, 6 => 0x1f80001f807800380078007003c0fffffffffffffffffc3c3c71e19fe00007e01ffc0001fffffff0003ffc003f00ffffffffffffffff87ffe0000007fffffff8007803c03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0249fc92887e003e803e81f41f1c71c71c42278dcd99999b6ccabffe490090fffffff55555492af9248925225fff4a227ffffffc000cb2fffd92d55b3dbfffffbffffe7e0124fe49e43fe01fe01fc0ff0c927f009fc2f1f8f8f0f0f1c7867fffffffffc449048555555b6a83
  | 0, 1 => 0xdb6fffd92f77b3dbfffffbffffe7f236dfedff77fe89ffddfffff0e400002400f209400ff00fe00001fc8db7fb7ccdf322777777ffb83492fff48011112caffffc001ffe7e0124fe49e436801fe01fc0aa0e49124a44b99a8444eeeeeff8000db7ffedfe262b5ddffffd0a3fff
  | 0, 2 => 0x6dbfdbdddb7dbffffffffffff3c73c73cc667fdcdf999fb6fcaff91b6ff6f8892000aaaaab6d507f80924025f90ff802ad52ab5540ffffffffffffed353fffffff541c9224948971109657555556d55f249124a44bbfa9444fefefff8000493f804fe048f078707070e3823
  | 0, 3 => 0x24900026d0884c2400000400001edb01fec07a1c0e0e1e1e1c70f312492b52482f09343f0f0f1c0799248925225fdd4a227ff77ffc000fc0249fc924079803b803b81dc1edb7ffa401bbd9edffffe892fff1b6f6da4db0016bbbaaaaab6aaf96dbfa56ffdfdfe7e7f7f7fffc33
  | 0, 4 => 0x249fc027f0a87e243c283c51e018000000000eedbedeaaaaa9255f2db7f4adff8892090aaaaab6d007b6dfff9216ef67b7ffffe6dbffccb2fffc909ddb7dbffffff6dffe6d97ffec85aad9edfffffdf6fff246e492490f2094bbff00fe00079248492d927ff4a222aaaaa4aa83
  | 0, 5 => 0x924492912eeea5113fbbbffe0007e0124fe49e43ec01fe01fc0ee0c92646f6932f1f8f85a5a5aaad61fffffffffffffffffffffffffff249fc027f161c9e5e96969554a7ffffffffff777fdedfdddffffeac9d89d892722ff807f00ff03f81ffff6dbfda7ffffffffaaff4bfff
  | 0, 6 => 0x249fc027f0bc6c343c3c3c71401fffedb49b7ffffffffffffff55f3ffffffffffffb4d4fffffffd507b6dfffb25e662595ffffd5b7ffc0004800120bc24103c3c3c700005b6fe95bff337c9e9dddddffe08ff00927f24857206faa55aa9557e493f804fe178f878787878e3823
  | 0, 7 => 0xcb2fffc92975b3dbfffffb7dffe36ddb6b768eef69a8aaaaa92aa0db6edb5bb40016bbb00000007ffffff2480484449048000000000000006dbfdbc0000002aaaaadb5419201201248443f001e001e00f00ffb7f6ffff8892090aaaaab6d50607fb6c06d86f007f807f80fc03c
  | 0, 8 => 0xffcefbffbe66f9b9bbbbbbffdd58000000000cc8321222222001153ffffffffffa9ff90ffaaff6ff87f80493f92400900055005502a83fffffffffffffffffffffffffffc922494897ffd2889fffffff0003ffe490090889209000000000001df7248048089f7ffa222224957c
  | 0, 9 => 0xe38ebae3ac44f1b9b33bb37f9957ffdb6ff69ffffffffeabfd2fffff00000000f21ff0055005402a804936804da178fc7c78287843c33fc0249fc93c87fc03fc03f81fe1f7dfbef7ec227dfff99999b6ffffffedb7fb4fbbfff6ff44fe97fd7fffffffffccdf37b777777ffbab
  | 0, 10 => 0xe38efbffbc44f1b9bbbbbbffdd5b6dc920120eeffffeaaaaa9255f2db7f4adffaf9f8f8fafafbef867fff6dbfda7d4ffc87f807f03fc3249fd2b7fcbc7e3e3ebebefbe19924fe013f85e3f1f1e1e1e38f0cfcf208008099bc6e644444492250493f804fe178fc7c787878e3c33
  | 0, 11 => 0x6dbfed6ff0bc7efefc3c3c71fff924da01368002d1700000000f0cc0ff6d80db0de00ff00ff01f8079fc8db7fb7fd4ff807fd57fb7fc3f3cebaf3ae66f1b9bbbbbbff9957e4fe4fff9fe3fff1ffe1ff8ffcfffe49009099be6f644444492251fff6dbfda444904855005502a83
  | 0, 12 => 0xffffe427f3fffffffd7d7d75ebf924c8001205e3f1f0a0a0a1050c3fd89b7f24f2fff07ff05fe17f9e925fffb25a222595ffffd5b7ffc0006dbfdbdddb7dbfffffffffffffffffffff1124121555556daa0e49124a44b8880000aaaaab68000493f804fe178fc7c787878e3c33
  | 0, 13 => 0xdb603fd80f4201c003c2838a1e001fedb01b61bc01a801fe03f0003fffffffffaf9f8f8fafafbefd67f80493f927bbffb7ffaaff4bfff0000000001c837c015401500aa07fffffffffdfbf7f7fffff7dfffff6edb7fb4f21ffbbff00fe07ffed80492d92000b58000000003fc3
  | 0, 14 => 0x492012c000000002a805a000000124b64800000000000000aa0f9e7fe39fe193e6f6ececedf7657fffff9cff4cdf37b767676fbb2befbffffffc44fbfffbbbbbfffffc9020848852250889dd99df60003fffdf7ff699be6f6eeccefb7757fffffffffffffffffffffffffff
  | 0, 15 => 0xfbee3ffb8e46f1b9b3b3b3ef9d500024900960ac00de01fe03f00f3f91b6ff6ffffff44fffffffff87ff1cf3ff3489f373776677dbbab0c31450c51990e464444440066a81b01b000601c000e001e0070030927f009fc2f1fbfbf0f0f1c7afffc84b7f93f97ff827f87ff1ffc3
  | 1, 0 => 0x49202d48000000c0c00000001e60000618e1acc8321266666493354001b6ff6f6641909bbbbbb6ddaffff6dadda7ffffffaaaaaa4bfff6db9240240005aeec0000000abe7f6fedffffffffff9fffffffffce491b6ff6fffe9444fffffffd5060009252258000000555555b4000
  | 1, 1 => 0x924492912fffa5113ffffffe00071ffdf71f63378ded99dd9bfccaa08124204a1928444ececedf0001c77e79c79089e37fe66666db33e249b4026d0bc7e3e14141421e19ffff9e71e5337cded99999b6ccaa49124a44bffe9444fffffff80012488210214cd4222666666d8000
  | 1, 2 => 0x7fffffffff337cdeddddddffeeac000000000506070705050410298493f804fe0409048505050a2803fffdb6936e66f9bdbbbbbbfe894136fe913fe5fff1f9e1ffe3ff0cd24bffdb6c4444b2bffffa147fffc71c77f71889e373676767df3aa
  | 1, 3 => 0x9240000003ffa511155555240007e0124fe49643fc01fc01fc0fe0f6d80ff603d0e04040f0f0e38500037248048000005d8000000003c18600718079b064244c4c48226a71c71c71c42279fdf99999b6ddfbf90927f24fa9ff00ff00fe07f87c71df1cf7089e373767676fbb2b
  | 1, 4 => 0xfff9240243ea7fe415401500aa07fffffffff99ad777ffff56dfffffffffffffffffffffffffffffff248925225fff6fb7fffffffd57c0000000001dda511155555240007ffedb49b7ffffffffffffff55f39e6480090193e6f64444449225092405a9002830383828282083cc
  | 1, 5 => 0x71860065bb0646444cc41222a00024900960000000015402d0003ffff909fc99be6f6e4e4e5d7257f80db7fb7f90ff807fd57fb7fc3900249fc93c825003fc03f81541fe0124fe49e4ffe0ffe0bfc2ff3edb7f4adffffffcfcffffffff867248925225d7c48207d7d7df4000
  | 1, 6 => 0xefbf7defd844f9bdb333336ddd58000000000cc832122222200115006e49009005600ff00550090079fff6dbfda4cdf37b7722774bbabfffffffffe66fbfffbbbbbffffffffffffffff53ff21ff55fedff0db6edb5bb40016bbb00000007fff248925225fff4a227ffffffc000
  | 1, 7 => 0x924492912fea25003feabfda000124da01368543f121e001e00f00c927f489ff2f1f8f8f0faf1ef867df1cf3df3089f7f3666666dbfeb6dbb6d6ed1995eeec4444401fffc1024948962250889dddddff00000ff6d80db0d800f800fa01e8061c71d75e75889e373777777ff32a
  | 1, 8 => 0xfc0249fc93c87fc03fc03f81fe1fe4fe4fff910241215541568aa0f9e7de39f6113eefecccccdb7e77c71cf3ff3089e373776677dbbabfffffffffe2248242aaaaadb54180036dfede0000001555556daa0fbefcf38f2113efffcccccdb6efdfb76dbfda790ffddff807f03fff
  | 1, 9 => 0xe788200200ccffb995111524a947fffffffff7f7fdfdfdfdffffeed24bffd2004444b2bffff0007ff9248001201d9d4a2200002f5c000fffffffffeeeffbdbfbbbffffd5b60124b648443f601e001e00ff0c927f009fc2f7f8fff0f5f1d787fff1040040489f37322222249128
  | 1, 10 => 0xfc0249fc93c87fc03fc03f81fe18c38c38c33998023206660490350000000000664100011111000000493fb7fff978fc7c7d7d7df7eb30006c025b000000028282851401f1c73cf7cc2278dcd99999b6eeafcf38e38e299bc6e6cccccdb6655c71df7ff7889e373777777ffbab
  | 1, 11 => 0xffffbef3ee66f9bdbbbbbbff99500000000000ac00de00aa01200f3fff6da4db8892090aaaaab68000db76dadda3bbffffaaaaaa4bfff240249fc90887e003e803e81f41924da01368443f171e001e00f0cc9240009b4333b4d400005490007ffffffffffddfffb7ff77ffffeb
  | 1, 12 => 0x1bd80c0000000282828a140124fe013f8fefffffebebebaf5fc000000000270d86850505082861f80db7fb7f90ff807fd57fb7fc3000249fc900000002a802a81541f1c71c71c42278dcd99999b6ccabf00927f24f21ff2bff00fe07fffb6c07fb01e8703838787871c3cc
  | 1, 13 => 0xff9ff9fffa64f9bdbbbb3bfddd5c920000001335088888888920001b6edb5bb40016bbb00000007ffff80db7fb7c009000555555b6a836dbffffffc005aeeeaaaaadbfff80000000000009656000000055f20810420423329444fcccfdb0001fffffffffffffb7b7fffffffbab
  | 1, 14 => 0xdb602dd8034381c1c3c143841e649236dfedf1100001555556daa0c927f009fc2b1f8f0f0e0f1c7846925ffe925a222595ffff80b7ffcb6dfc027f2be7e3e3c3c3c71e19edb7ffa4019989657fffe000fff3efbfffeebddfcfefffffefffffdffffffffffd4ffc87fd57fb7fc3
  | 1, 15 => 0xf7dffaf7fe66f9bdbbbbbbffd95fffc920121ffffffeaaaaa9255f0000000000776df6f55555492af9d75c7bd71089e3f3e66666db3ee0002496c9000000000000001541924da013685e3f1f1e0a1e10f0cff00925b24f21ff0055005407f87df7fffdff2ebf7fffffff6fbfff
  | 2, 0 => 0xdb602400034381c1c14141040a67ffff213f95f3f1f1e1e1e38f0cc0fe4900900de00ff00550090079f93f93ffe7d0ffc87fd07fa3fc3fffffffffebe7e3e3ebebefbf59c922494897ffd2889fffffff0003fffffffff8896bbbaaaaab6fffedb76dadda000904800000002a83
  | 2, 1 => 0x9d80036034003e003c00700185b6fe95bfffff69a9fffffffa00e49004a403d0e04040f0f0e38001f80d93fb67f8ffa07ff87fe3fc3ffffe427f3fffffffd7d7d75ebfdb6fe013f9ffff9f9ebebebaf0ce401202448ff09440fff0ffc0001fffffffffd54fc487d557db7e83
  | 2, 2 => 0xfffffffffebe6c343ebebefb541da4fe05bf9fe3f9f1ffe1ff8f0cc0ff6d80db088009000aa0168001fc8925225fffffa27ffffffd540fffff6b7ffffffffffffffffebffe4fe013f9fe3fff1ebe1eb8f5ce491200048ffe9444f5f5f5d0001fffffffffffffffffffffffffff
  | 2, 3 => 0xfe40000003ffffd115555524aa07fffffffffffff9f9ffffffffacedb6400090ffffcfc55555492861fffffffffffcfffc7ffd7ff7ff3ffffffffffea6d243feabfdb541fffc9201215f3f1f0a0a0a1050c36d80ff60380800000a0a0a2850004892402586f0022007f80fc000
  | 2, 4 => 0xfffffffffffffff53ffffffffe1fffc920121fff69a8aaaaa920002db764a4dbffffcfcfffffffa861248000000444000000000000000fc9fc9fff2bc7e3e3ebc3ef1f59fffc924921ffffffffeabfd255f2d91b4ad6fffffc44ffffffff807f932000487f8fffc2aa82a41570
  | 2, 5 => 0xfe4249fc93ffffd13fd57fa5fe1fffff213f911241214141428a00ffff6900d8ffffffff5f5f5d2af9ffffdbffe7fffffffffaffebffffc9b49fed3fc7ffe3fd43fa1ff9c920004801ffd2889feabfd20003fff6da4dbfffb4d4fffffff8001fffffffffffffffffffffffffff
  | 2, 6 => 0x1b00013b006800380078007003c0fffffffffffffffffffffffffffff236dfedffff6889fffffffaa0fffffffffffffffffffffffffffffff6c84da7fffffffaaafa4bd7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
  | 6 => 1
  | 7 => 530
  | 8 => 558
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x2e2ac783
  | 7, 0 => 0x1d4a22ce1cfaceec1caf01861cadccc41c9b82401c1b4f211bbca6341b37b0251ad7126d1ad303bf19a37236195e111b1931313f18fa93691874ded0175808f0173fb097166030cc163e723d163044fe160187df14e9bf2213b00445137d159a12f79db512210860120d0f3e11ed677b1184775f10e7060f1058ad200fd0eae90e9bbe830e602a860e150fb00dffa8a60d69f8b30d3bfd930cbe7aec0c7fb08e0c7697f70c51f0e90b9cd77b0a9c659f0a91bd830a57795009e815d908ff05a50868d31f0854b334076ca8b5073101d606ce89bb0627bcbf057d9fd90536ccb804c274a204bc7839039d8bc8034829b8025be68501d9bbc600ddacaa00957acb
  | 7, 1 => 0x3bc6ce883bac22e33b8dcaae3b869eb03b56b80b3ae5d7123a6dfa2b398866643966a7d5390a1faa383a15fa37235dc336a54b323652973f362166ce35d2ac5935c8ed5935179ab534ee810e3431acea341521d833a1d4ea3347b6d533153461328181fc32607e9c30fdb59830be6335300dcf042fa1bc442ee83a8a2e5488252de920fd2d121e5d2cc663a72cbc75032c76e7bc2ba1668d2b7899f42b38974a29e3487528f587ba28d3909a289969d027a4732127658a0526c7b7642636069325b64e9e24e08d7224b2ba8124a356ad23d66c012362218522e324e622d4f880223690b121fd997521f97daf21aef5ac2095c4821f545e271df8bd821dc56f2a
  | 7, 2 => 0x610e0eaf6107235260ec502060c749655ff72cc25ff310fc5fc444005f337e7d5ecd45525e7eeda35e4d2a625e2af37d5d448e255d2738d75a3f1ea55a25d20559b96e7758e63e3957896fd057070c4f5663235b552e0ff854dc619954d16d1a547a41505429d84b53fe502253f4d42853e2c529530f619e51bceae6518a81b5508cb8124f29e0d14ee0995c4e924c5f4deb8f024dd2f6ac4d8ff10f4d5727714d3882744c940c4e4c76b6584bd466e34b6c32654a80849f4a6c5dec495d7fa1477d641f47227eea46d02a5143c02be1427d6d00425cbab84141bd05412b806d40b0f8cf3fd7371e3f9d4b453f61959f3f4384b93e5784fc3c3132a73c0b48e5
  | 7, 3 => 0x7d3698b97d2cd0197cea88a37c7c0eb27bfd909a7bf5e21c7b4e07a07b2246947b11f1f27a5ea1907a5cce3079f6d084786ac26e78273e62776d562d77210dc97703b2f7763e52c0761b00327570a5497567283f73405c56728c1df771b9222870abd6ca708d871c708c04e0705096566fbc41e66f600dd86e295eb96df22b9e6cd6c8606c7422766c5f0b096c15e9156be9d66b6bc734426af397156ab608506a7398016a42d5ae6889e0736810f87c67ba188f6788b519675cdf696747949566dbb40166c92d0466b9042165cee4de65a07173655ca04e6501cb2c64e7d4c5642f99e063e67dd563e0daa362fa3f2962e40f5e62ccf2c46274322f622c7885
  | 7, 4 => 0x9f25729f9f07a1fc9ef5815a9e57715f9e176ecb9dbfc3e49c5450049c2486ca9b69b2ca9afabf3e9a8f70539a3e72399a1f044199eba47299d39a8b996a544a993a630598d1428797acbdb19757991a9741ea3196cdc56793cbe0d293b70d16928f3749915194519126458f9117501e90c20f4b9066cae3901b65d28faa386b8f3c0d418f212ce38f156fc48eec82708e1bccad8d6b0b468d31ab898c5bedf68b25766d8a6c67b38980eeec896c9c9e88856b3a882df26788100a5d879cb8be86b926c8860495ee8542277c84948c63848f9194842f58ea842ce8478327345182bdd06b8159c9f080a90889806297bd80564e057d6c15fc7d4e079d7d3a4b53
  | 7, 5 => 0xbffe1095bfee87bcbe86551cbdd6c696bda6d551bd57b953bd482c64bd339cbebc62989dbba7e2a8b98de3f4b9375b9fb9012b50b8d73c9cb89c9b0fb89a4bd5b86da8c8b7ae08a2b7a1f54db6925245b5a174f8b57b861fb55bb435b50a61c8b4f0b391b4beab55b398956eb374fb76b2df2d80b28eac9cb265586eb14d27d4b12eba5eb01b0840aff5525cafc067caafa095e0af95b2a8af7d8e39af12edf9ae42d19aae253d11aded6138ac124d99abb50135ab739c09aafa63baa7bcc1fba6daaecca6d67604a596f8baa56db6dba55672b6a4d3afe8a4c2c051a49e2640a454e127a2d128c4a213cf20a20951b7a1d88848a13bc272a02c1f6a9fdbda65
  | 7, 6 => 0xdad63e3ad988d2ead8726130d82b1f97d7d56081d7c9d0fdd7547389d74fbb92d74b9fccd71e4fb4d6ecf6dfd654ba97d6076318d5fe0f03d58334a3d53a5323d42cda16d40d082cd3e51f19d3dcf19fd3885ee8d227c0c0d1012d1bcfe00e55cf426a46cf1008b0cf007eb0ce2a00c4ce229952ce143b7dce135fd6cdb5eb8acdb430fbcd3d5fe9cc493475cb82671bcb503a95cad384d9c9e741a6c952a32ec945605bc8bc96b5c8844109c6db6c58c639282cc5f95e5cc5f8d7a5c5baed76c55f6b4ec5186684c4b2ba15c48290e4c463f80ac4484cb1c439c78cc3cbc00ac3545502c21db6f2c219e298c219a844c1816788c1609695c11c134cc03691f8
  | 7, 7 => 0xf874c9fbf84907b6f7aedcd5f766e720f72cb833f6d0cfe9f6be1b59f5ef30d3f5aa601df5a8419df473714bf447d024f2ea46def2967310f1ee5b8bf0f93e04f0efa983efeb3a30efc8a02feefdf988eeaa9cb3ee9f484bee5db8d9ee5c41c7edc161b4edb5ee6dedb1d2a7ed7f06a7ec9fdfe5ebe9a055ebbf6fd7eba62559eb7388ebeb5b6847ead9fd4deab87239e9f30323e9a35f3de988f496e984d8d0e9615dc4e6e9c486e6c04563e603d098e5fdd998e5eb0704e5ba54d6e3e840e8e316bd54e29b2344e20e9720e1e899f6e1c859c1e0cf0ae9dedfcd84debbf3e3de6f68a2ddbba01fdd1950dedd0fc000dc9f5b07dbc2816ddb8828b0db57c61a
  | 7, 8 => 0xff6babe3fed01455feb05e48fe2600bafdf39789fde618fefdacc1effd8d0b63fd77de46fb44f4a7fac6a98ffa82cad5fa77f12afa73d564f9fde3c6f906bdb1f905cab7f8b10098
  | 8, 0 => 0x19056fde18d249fc182316f11795e897168f19c1165c071914d8760713f182571398ef501363b45d13172ba712621fea1203cd3d12034bf411f56dd811337061100673930fd78a7a0fccaf800f3fa5900f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0dc84fe20d82bce40d35e4690ce9471e0c773f860c5d09e50adca4e30ab35a530a7b81a90a7084620a6e173a0a39349c0a332f510a318f150a1fa6d6089092cb0833f081074f616d074f5184072f7f9a069910f805dedabf053879fc04f8aa7204d9263804c063540449746d03c5ab72039fa6b5030285c302aad2c5029f3d0302364b0c01dbcf08012c9525011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x378e462f37839df336b8da2f36749073353ad8eb351f28e73517af45346eef693464a5e4340a2dc333fa8a6f32c3fab132624d2e326090e2321af59831f62cad31cd2cc231a90883316461b031604e14315793512f6adf782ee480802e33970b2d964cd22d616a342d3767d92cfa0dc62b6edaf12adb030f2a709c152a4383fa29c1469029bd37e2299e18fb2946da27292cd5a02770017726404a9025c7729b25b8ea7e254a64ef25050bbd24ebbc022406283b23511c7e2337f35b22a83ace224ab55920d44a15209f67771f6c42e51f233dd11e9031351dedaf2f1ca7503e1c726da01c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ac0a687
  | 8, 2 => 0x54faa4b654e7127f53af9a6d520cb6185169f3c25146eedb4f47666b4f3dc68f4ef8d9b44ee79c974d654bd94d4d1ae64d1f0d0a4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4b1a6c944ad6c4c94a3e124249e3d24e4982a83a493fdda948f213334881287348729a87485d335647aa86504750e8494732c7a1465f8381460f7327454ab35b4518904744bce07c44542e9c43007ac44210a9cf41bf3ebf41270551411db98441063c8740fbaa5140bb7374404f1c0b3ff68f7c3f6bf1183f22939f3ef803273ea9d6383e95daab3e26646d3d79f0be3d4653de3ceb48163c1a0eb13bef7fd43b7a38d33b772aa23a93fdb63a5d6d8d38e13390
  | 8, 3 => 0x6ff842d26fefbffa6fe334a96fdeeb236f18262b6ece9a516e9f6f316def1a866d9071996d7021b16caaddd26c3fb0cc6c2af9786be756ea6ad2bbe86a43e06669a020e9694327da687be4eb686b79bd66a83bea668492776673a3f365ac0cb865a9e55465a3f96a658d4dec64fe0ced63e0daa3632cf8986256236e623d59bb61ea5a3f61aab76f6176ff936123ef47611f4c9560e283725fe8db155fbbd8765faa0f485f0070025ed814615ec4e5225e2929975e10b92b5d9313835c99a7b05c0969285bbbe13e5b642e405b5f44915ab1743c59e3bf5459e10fc758e90c75583fe4dd5709eed657071c3856821911561caa3e55802c5955432b30551bf51d
  | 8, 4 => 0x8f532f108ed83cbc8e8a72468d8d8c8c8d6196138cf9d90f8ca426748c564a1f8b46ae338af104c38abc432d891d8b7388d05816887fc31787eccaff879cb8be878f7c00873a78128679d8ee84a4eb09848e733984554d6184515c6283f51b85838f11738379858d82d244e082912c5381825f168166b81280bf2f298028538a7fe33ba27fd0a08c7fc58d287f4e6f717f3218677e66cd0b7e64327c7dbe67387d7af2fe7cd1c3137cc8d37b7c5139427be224367b71e4607b4f81ea7b0410d47a73dcc57a4a86af7a32246e79eed83c79925e6377e7dc9d77666fac7703944876104223757c98e974b531aa7433b9e7726882b67265fc2771e3484c705be07b
  | 8, 5 => 0xaec60e88ae13f666ade478c5adb40031acd12ef0ac905a35ac857047ac0707d9ab8d39dcab8343f3aa57ed2ba854886da8249728a7b6a8d1a787170ba7325707a6c36e48a69ea38aa641cd3da5bb94fba54897d8a4a1cf37a4219285a3a5a005a390573ea2dc573ea22ad984a1b7ccb9a1227608a0cdf1f5a01ea3699f796eda9f7083209f0c4dd99ea809f79e6b37349d99e6009d88b8ae9cf57c319c2db8489b2729919af4a6149a6fb15599f3538199eba47298a02c33988a940b980b9786971b78fa96c7ac3d969dce7695cf9faa95a5e4029430861d93ef512a93ed392e9315886a92e93b1e92e0a5cc92b76c1d925864339117501e90bdf752904481bd
  | 8, 6 => 0xcb4cccc0cb0bf4d2caea6e3dcaada87dcaa8a944c9eba3e0c9dc7472c949d226c7b2b977c6ff1725c6961c3bc5d12534c5abd254c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc29e68eec28895cfc23db30dc1c961a3c1c2c016c1a17268c188a4c0c0b1d38bc01f313fbffa6377bf932072bf604b5fbeaa9bedbe47eddbbe46a967bdbf2075bd803bb0bd29a123bc99bf6dbc493651bbe65413bb73ec4ebb57e24fbaf6b536bac7e909bac266c8ba6412eaba5dd02cb917cd8fb8fca74cb8d96746b89cf869b87c35b6b873dd03b78bf1b0b6d8d75bb6ad522db5f3d32ab4005fd8b38bd90ab36f1e86b359fd8cb3294770b270e6dfb1b9b89caf18598a
  | 8, 7 => 0xeb94363ceb6e52dfe9c11186e92179cde8518078e7b46f4be7484ecae646e807e642a797e605e7c2e5b3348ae4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e2699555e1e9a166e1daa23be1b418c1e10fd8a6e052c65fdff6d8e6dfdc66f4dfb16006dfae7212df632782df333469ded08536dd4e61d9dcdb46dbdcae7700dc400327da3e4308da3bba91da1a38e2d9ce1a0cd980a4dad8bf007fd85ec19bd7e537bfd7202886d56a2110d553ab03d4faffb6d49761c3d4029aa7d3803890d303e22ad2cc32a8d22a196ad220727dd12c9509d0a04b2cd051f780cf7e006acf3c511ccf1e1ca8cd75390ecd087d4bccf611f9ccaea0ebcb510693
  | 8, 8 => 0xff8781e4ff4ee851ff1600c5fea82cddfe1aa226fe02d276fdae81a5fbfa4a8afb8c9ad2fb7f6cb6fa7fc083f9eda84ff9cf5244f98187cef9305a69f7e6f7f4f7705476f76ac41ff6ba45b7f6968bb6f5d284e5f50052a3f4ea3e47f4d53b27f4d26aa8f498f3c6f4985f28f3481209f2d2750bf2301733f1714c2bf1551f9cf0fd7c3cf0fa02bdf0f93e04f0cb414af0c94cbff0af7675f09d6ea6efced22eee9ef714ee18f3a5ed407379ec49cb77ec02065ceb9a0147
  | 9, 0 => 0xebbf6fd7d54d50f2d292fa8ecbc2a3a1c439c78cbe137c31b777c4cfb34acaf8b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d4328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe429b9032415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0xc022a400000000081c051008181520100000004993508040000000064d4201000000061601880000000006005520086a184010d0488001c05100b54d42000302c40202048803088a9000000000000000005842548040000001165142004a9284020000000000000018381620080a0040184454804000000025494201
  | 7, 1 => 0x849084020e054805aa6a1000091520000000006120388020207100000000000700c40000000008000000100000002000000040000000a0a0b100601152000502a40212018801326a100631152008080c4001645480400000004551420000000000000000000407100000000032a8a8400c4314800320710080000000
  | 7, 2 => 0xc824402000000082405100965142006218a4000000000f106a900a64d42018aa2840319150802326a1008480a2010b02a40200000000008a080611152008aa284020000000d82011000000000200000006000000000000001800000010d02a40258054800240b10006412201000000040000000a2a8a10086815201
  | 7, 3 => 0xc81c402120548041c6a9000580a201c020a401192508060209100048062004c9a8400551508030242100800000028aa2840016454803008a900354062000b01c4000000000000090800000000300000007084248040000000354d42010901c4020000000c0000001848162000b00c40108424805aa6a1008480e201
  | 7, 4 => 0x60000000d906490080000003000000038c4548030884900e00d52000301c4021935080000000000000000200000004000384002c0a900e01052000301440202430802326a100800000030c9284020e0188002c07100800000000102c400d5350801320a100455142000702440016304800000000126414200
  | 7, 5 => 0x900c40180354801326a100430162004c0aa402120588040000000264142002c9a840380414800322a100c55142008281c40000000000246a900008162000722a4020000000e0a03100008c52000302a402c8324804322a100864122010902c4018c4548062a051008000000000000003193508030884900b6015201
  | 7, 6 => 0xe0548040c0b1008000000203024402000000082a0a1002651420100000007191508000000000000121008c81c40000000009aa6a10006514201000000060e048800140a9008000000000000004000000040000001300c1200c422a4020000000c0000000164d42018a82a40200000003086a9008640e201
  | 7, 7 => 0x55150804326a100c6494201000000050504880188629008391520000000007180548040000001000000030922a4020000000f086a900b10c52014a92840200058403020b100019092018a80c401843548040000001800000030b18a4018c0588000c0b100800000020c9a8400d80548061a8610000000002
  | 7, 8 => 0x702a40384354802120b100800000000a828401191508021a01100000000030902a40200000000140a900800000000c824402000000018060900000000004c82840180414802322a100164d420086a18403803548020280100038c12000000000655150806324a100c350c2010701440206304800040b10000000003
  | 7, 9 => 0xb01c400120288040407100000000020c81c4020000000400070804551420100000004993508040000000064d42010000000400038400248a900058062000100c400c03048000000000000000020c9a840099350804328a10080000002000000050d430800000000000012100c282c4000000000e320a90080000000
  | 7, 10 => 0x301c40319250804340a900b140620003014402c0304801b00a900000000000000000659350804240a9008000e100c01aa400060288060882900164d4200000000070d0588001c86100000000006a9a84020205880024071008000000300000005843548030884900800000020918240041100802326a10043006200
  | 7, 11 => 0xc2212403801548000c0a90084816200010244000000000a0201100421092010100c400190488040000000620d52018220a4010d43080000090800580e2006c02a403014008010a42100c64d42010a8284000e3148000c07100e20d52018c8a840019250804040b100214842010b00c4000000000e326a10080000000
  | 7, 12 => 0x1601880000090806311520000000000160388060a82100800000020b0144020000000c0000001364122006218a40184354803024210080016100c222a40216028804002a080c350c200208804010c0488000000000360152018c9a8400020388000000001800000030000000108424804000000180000000
  | 7, 13 => 0x80a00400194508059064900858152010000000400000000040b100160152000902c4000000000e020b100610952010b00c4018c4548040000001000000030918a400060488061207100c601520100000007842548063207100818122012c9a8400000000082c07100c240a2018220a40105410804324a10080000003
  | 7, 14 => 0xc022a40000000002326a100000000030c81c4020e008801302a900848162016218a40000000005b02a90062115201000000070d018800000000100806200c00aa40019150804b28a100631152016c02a40202048800000000100000003000000058c454804046a900424152016419240216038803088a90000000001
  | 7, 15 => 0x4ca284038d0588001c0310063115200000000070d430805aa0b1006111520100000007044148000000000265142018c92840309048807108a900800161000000000019038804000000180000002c622a40000000004000000015454200c422a40298154804240b100e10d52008c02a4024110080000000004340e200
  | 7, 16 => 0x905200c222a4000000000c006a08000000000c222a402160188030242100819152010c82440390058800b00a90005812200000000019105880000000010000e100
  | 8, 0 => 0x2420000038400006008000016100000042000040040000000018001210100000006000184040001080000000000000c20200038400000000100000000000a82020000000c0003080000000020021a20000048404000308080002100002022000000000c000708000104100000242020001840000860800000a101
  | 8, 1 => 0x20a20200038400000b0800000000300218202000000080082880800021000022a2000032440400030800010c101000000040031440400000018000000100024202004044000000001800000030001c2000000000c00000010000000000004200001044000003080001081010000c20000058400004288080115100
  | 8, 2 => 0x1c20000100400000708080000002000242000005840000420808010110000000002000484000003080800000000000c20000430400000000180000002000042000005840400030808001210000000002003044000000001000161010000c20200058400006a080000021000001420200000008006088000104101
  | 8, 3 => 0x20004840000800800000000000000000000584000009080000061000021820200058400006a880000000020022a200003504040007080000c010000000000003004000062880800c910100000002002504040082880000d41010002c200000084000062880800151010000000200354400000908000015100
  | 8, 4 => 0x282000015440000848808000000000000000000384040000000801051010021a2020000000c0084880800000000000000400424404000708000000001001282020035040000000000001610100000004003044000000000000000030020a20000000004000b080000000020000420000018400000000100040100
  | 8, 5 => 0xc20200008400000708000105100000000040003840000420808000e1000022a202003044000000000801011000020820200104400002a880000851010000c20000048404000000180084101002182000021040400828800000610000000006004104040007080800121000002c20200354400000908080000003
  | 8, 6 => 0x6000184040007080800000020001c2000000000000050808010d1010018820000048400006a0808010d1000012a2020035440400000000010c10000080200000284040003080000c91010000000200354404008008000115101000242000045040000010800010c1000002c20200434400000708000016100
  | 8, 7 => 0x2420000310404000000100000000000aa20000054404000b08080012100000000000045040400030800000e1000002a2000000000c006a880000000030001c20200450404000000000000002001a8200000184000000000000c110000000002000384040001080000000000000000000008400004a88080006101
  | 8, 8 => 0x28200000484000009080000121010002c20000018404002a8808000a10100000006000584000007080000141000002c20200038404000b080800061000000000200018404008a0800000e1000020a2000000000c004a0808010510000190202000000080000001800061000001420200038400006408080115101
  | 8, 9 => 0x2a2000000000c002a080800021000000000000018404000a880800000000020a202000484000062880000c510000218202000584040000001000000000022a20000450404000308080054101002082000004840400000000000610100080200000384040062080000551010000c20200400400000708000012101
  | 8, 10 => 0x24200000184040000001800000020002c2020000000c0064880800000030002c202004204040000000800551010001c200000484000000001000161010021a20200420404002a880000000000000000600018400000b080800000030002c20200000000000308080054101001aa20000048400000108000016100
  | 8, 11 => 0x800628800000a1010000000400018400000b0808000210000000002000000040062080000161000000420000410400000000100016100000a820000058404002a080000c510000000002003504040000001000c510100000006003244040009080801141000019220200310404000b08080014100
  | 8, 12 => 0xc200000484040000001800941010002a20200000008000308000000001000000060002840400000008000e1010001420200008400008688000094101000000020004840000030808000000200212202000544000084080800061000002c200004244040007080800000010021820200048404000b08080000000
  | 8, 13 => 0x4200004504000000001000161000012a20200150400000a8808001510100000006000504000000000000000020002c200000384000005080800121010018220000104400006a080800000030000000600058400002a0800000e10000108202000384040007080800000020000000200410404000000000015101
  | 8, 14 => 0x142020043440000030800000a101000000060000000000428808000e10100000006000384040005080800c51000010a20200000000004a88080016100000000060002840400000018000a101000242020000000c0000001000d51010021a20200410400008088000016100000042000000000000000010010d101
  | 8, 15 => 0x2a20200038404000308000015101001902020045440000600800000610000082200000544040005080800161000001c20200028404000b080800000010002420000038404000a88080002100000000020005440400090800000e1010000000200450404000b08080012101000142020004840400000018000e101
  | 8, 16 => 0x2000484000009080800000000000000200048404006a880800061010001c20000000000002a88080015101000000040000000c000108000115101000a8200000384040062080000c51000002c200000000080001080000151010002c20000000008006408080015101000000060004840000070800000a101
  | 8, 17 => 0x84880800000030000000400048404008a880800d410000188202000284040009080800161000002a202004544040000001800c4101
  | 9, 0 => 0x800000000000000000000000000000000000001000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000020000000400000008000000100000002000000040000000800000000000000000000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 430 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 430 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 367 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 367 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282362880302103238245358398624235520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105060__k11_aux

theorem PEqualNP.Outside.V_meta_105060__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302103238245358398624235520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302103238245358398624235520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105060__k11_aux.upper, PEqualNP.Outside.V_meta_105060__k11_aux.lower⟩
