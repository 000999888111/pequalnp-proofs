import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128263__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x5c5c4c4c5c5c4c4c5c5c4c4c5c5c4c4c5c5c4c4c5c5c4c4c5c5c4c4c5c5c4c4c
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f5000005f5000005f5000005f5000005f5000005f5000005f5000005f500000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x6e6e6e6e4c4c4c4c6e6e6e6e4c4c4c4c6e6e6e6e4c4c4c4c6e6e6e6e4c4c4c4c
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5a5aaaaa505000005a5aaaaa505000005a5aaaaa505000005a5aaaaa50500000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa00aaff00000000aa00aaff00000000aa00aaff00000000aa00aaff000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xee00eecccccccc00ee00eecccccccc00ee00eecccccccc00ee00eecccccccc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00ccffcccccc00cc00ccffcccccc00cc00ccffcccccc00cc00ccffcccccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf00000fff0000000f00000fff0000000f00000fff0000000f00000fff00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x5f5c4c4c5f5c4c4c5f5c4c4c5f5c4c4c5f5c4c4c5f5c4c4c5f5c4c4c5f5c4c4c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x6e006e4c4c4c4c006e006e4c4c4c4c006e006e4c4c4c4c006e006e4c4c4c4c
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5e5e6e6e5c5c4c4c5e5e6e6e5c5c4c4c5e5e6e6e5c5c4c4c5e5e6e6e5c5c4c4c
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee00eeffcccccc00ee00eeffcccccc00ee00eeffcccccc00ee00eeffcccccc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5a00aa5f500000005a00aa5f500000005a00aa5f500000005a00aa5f500000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc00ccfffccccc00fc00ccfffccccc00fc00ccfffccccc00fc00ccfffccccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x5e006e5f5c4c4c005e006e5f5c4c4c005e006e5f5c4c4c005e006e5f5c4c4c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (7, 3), (4, 6), (4, 20), (7, 6), (16, 18), (16, 20), (17, 19), (23, 19), (21, 20), (23, 22)]
def r1sG : List Nat := [0, 1, 7, 4, 4, 7, 16, 16, 17, 23, 21, 23]
def r2sG : List Nat := [2, 3, 3, 6, 20, 6, 18, 20, 19, 19, 20, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0e3ca24f26
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0cb8b6f306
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 20), (8, 24), (9, 25), (12, 28), (16, 20), (16, 24), (17, 25), (21, 20), (29, 25), (29, 28)]
def r1sG : List Nat := [4, 8, 9, 12, 16, 16, 17, 21, 29, 29]
def r2sG : List Nat := [20, 24, 25, 28, 20, 24, 25, 20, 25, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [32010879112212]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30ee27c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff6ea6544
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (7, 3), (4, 6), (5, 37), (7, 6), (32, 33), (32, 34), (39, 35), (36, 37), (36, 38), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 1, 1, 7, 4, 5, 7, 32, 32, 39, 36, 36, 39, 39]
def r2sG : List Nat := [2, 3, 33, 3, 6, 37, 6, 33, 34, 35, 37, 38, 37, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111650818]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd1c3a310ccc1b337
  | 4, 0 => 0xe8dbe48cc694e452b8e17c76b6f5a4a5a71197399b5b931976e5fe7b717e631c3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000aa000000aa00000000ffaa00000000a0000000a0f0000000f0cc000000ccaa00000088
  | 0, 1 => 0xc0000000c0ff000000cc0f0000000f33000000335500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x14332103
  | 4, 0, 0 => 0x71c6471634b2164716a47269472184721642164421654
  | 5, 0, 0 => 0x72164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0326e01ff200c9a3e78c923248
  | 0, 1 => 0x3248ff2018736dcd91
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe916ae016d6a45083c70ad6d6ae
  | 0, 1 => 0x2850fffc38f5292951
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 33), (4, 20), (5, 37), (16, 20), (17, 49), (21, 20), (32, 33), (36, 37), (36, 52), (53, 37), (48, 49), (48, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [1, 4, 5, 16, 17, 21, 32, 36, 36, 53, 48, 48, 53, 53]
def r2sG : List Nat := [33, 20, 37, 20, 49, 20, 33, 37, 52, 37, 49, 52, 49, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502640047124]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5dd9e83f
  | 3, 0 => 0xc1f333a9760d91526e404de7368981e82907a00d25e8dc2c
  | 4, 0 => 0x9f0353f577ec0a57760d9152531db19e4b506e33407602210617c059
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cf30033000000000c00cc000c00ce2002200000000cc00cc00c000022002200220022c0000000c000022002200200000
  | 0, 1 => 0xcc000000cf3000000330000c000c000c000c11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x618361231273625312433123
  | 4, 0, 0 => 0x6a984692b4061236a924a92746a124a9244
  | 5, 0, 0 => 0x6a924
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0377f200ff83235c883220
  | 0, 1 => 0x71fe38ce98dca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xabfd55b556d5fffd6d5a4a96d5
  | 0, 1 => 0xb17d3aaeba92a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 33), (8, 24), (9, 25), (16, 24), (17, 25), (17, 49), (56, 24), (57, 25), (32, 33), (41, 33), (48, 49), (57, 49)]
def r1sG : List Nat := [1, 8, 9, 16, 17, 17, 56, 57, 32, 41, 48, 57]
def r2sG : List Nat := [33, 24, 25, 24, 25, 49, 24, 25, 33, 33, 49, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [62917933799448]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12796d59
  | 4, 0 => 0xe0a8eabee013debfa7f82d974b3af45d3aad8827
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c000300000003000000c0c00000c0c0003000300030003000000c0c00000c0f03030300000000c000c000c00000202020202020202
  | 0, 1 => 0x3000300030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2508472404246042540424034
  | 5, 0, 0 => 0x25404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff88c0cf8ac6307fc0ac0ab5
  | 0, 1 => 0x539
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0decfe0de301f210defb5
  | 0, 1 => 0xf21
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_58 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_60 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_29

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (7, 3), (4, 6), (5, 37), (7, 6), (8, 10), (9, 11), (42, 10), (15, 11), (43, 11), (12, 14), (15, 14), (46, 14), (32, 33), (32, 34), (41, 33), (42, 34), (39, 35), (43, 35), (36, 37), (36, 38), (39, 37), (45, 37), (39, 38), (46, 38)]
def r1sG : List Nat := [0, 1, 1, 7, 4, 5, 7, 8, 9, 42, 15, 43, 12, 15, 46, 32, 32, 41, 42, 39, 43, 36, 36, 39, 45, 39, 46]
def r2sG : List Nat := [2, 3, 33, 3, 6, 37, 6, 10, 11, 10, 11, 11, 14, 14, 14, 33, 34, 33, 34, 35, 35, 37, 38, 37, 37, 38, 38]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 3
  | 5 => 28
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa25af1d76ec9c25a2e429321
  | 5, 0 => 0xf57e7fabf4a9f5c1f3b8b91fef72843cde89143fd4683e24cc33711ebdf12f0bac629d58a99c7068a49e7f3aa3ae237098fa57c17923caef6ce020e06b6a5fa7683a5af264175001628879105ba028a84d09940e47baaf734617139e3c20241119fcdcbd18baf7fa0f49110e0af1ee9b
  | 6, 0 => 0xd975ad84d37ae575d0d157b6cec1e1d5cb56f506aeeb55039e01e506983672418151f4be7f3856a27bde9db26bca2ef03f42ac8c3c6da0a314f99a1c14de6d04058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaaeeee00000000a0a00000a0a0333300003333ffff00000000ff000000ff00cccc0000cccca2a20000a2a2
  | 0, 1 => 0xaaaa00008888c0c00000c0c0ff000000ffff55550000555500000000ffffeeee0000eeee0f0f00000f0ff0f00000f0f0
  | 0, 2 => 0xffff0000aaaa888800008888f5f50000f5f5aaaa00000000ffff0000cccccccc00000000f3f30000f3f30a0a00000a0a
  | 0, 3 => 0xfcfc0000fcfcfafa0000fafaffff0000f0f00c0c00000c0caaaa0000a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x118254188044188204
  | 5, 0, 0 => 0x1882c4a8c417314413a56b312247518825628c5109d46209e0a31202f5105c75ab5013ad4624308a209cab5120e45a8c4a0954623912a2418275
  | 5, 0, 1 => 0x18827ca8c480e1462a84ea3138e45188e522dc480d146242aca31542c5188342a8da809d46289c8a24058b5
  | 6, 0, 0 => 0x189013b1803104e9518b8809d803105c7500c41395462da02761890a09d862404eb600c483916e312027618901391a63120276189013d1862404f6600c480b1743120276
  | 6, 0, 1 => 0x9013ad462406476
  | 7, 0, 0 => 0x3120275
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
  | 0, 0 => 0x7345adde792801c4123416391b7fff9401459fe034e372438a256e
  | 0, 1 => 0x7345891a2191228b3fffc65d2910006bffe79bdb80bc5c3fe87478
  | 0, 2 => 0xfffdedca60b123f6fb7cb9a0800fffdc91a712803f5faff8120906
  | 0, 3 => 0x7fc7e78ff4fafdffff9e00a050039a2c68
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3751a5dffe0090d000101a28024fff0048001fe032ebfed9a28024
  | 0, 1 => 0x3751a5d901c140003fede4572d1000ffb7ffffffc0fc7c7fe07070
  | 0, 2 => 0xfff1a5c060342bf2b9789ba8024fffffff9740003f1783a01a8d0e
  | 0, 3 => 0x7fd7ffbff5fafdfffc1d00e87c59ba8024
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
  | 4 => 2
  | 5 => 29
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa462cfce53a05b1e
  | 5, 0 => 0xfe8a9facfe0a371cfdcf4d87fa0b22b5c4efad0fbb9bf1d4a835d8cba352bff97c1ba1ea7b86ccb6773889187167d63b6c84bd6951914969506e7f2e4cae3097463cb7eb40a7d96c3bc4c09a3b576e79346dd3192f9f757d246b0ba3226161931e84921819a1794618ab88ae137fdc2e0cf9cc92
  | 6, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd91a4a0dbcaa8a54a7be4e76a2db35a467219c70578aea253c08d0233b576e792c66de410bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x420000038400000508000084100001002000031440000000000000610000000002003004018040100400c5200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0x733355bba3a998385775633544332
  | 6, 0 => 0x3555355555555335
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (7, 3), (4, 6), (4, 20), (5, 37), (7, 6), (16, 18), (16, 20), (17, 19), (17, 49), (23, 19), (21, 20), (23, 22), (32, 33), (32, 34), (39, 35), (36, 37), (36, 38), (36, 52), (39, 37), (53, 37), (39, 38), (48, 49), (48, 50), (48, 52), (53, 49), (55, 51), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 1, 1, 7, 4, 4, 5, 7, 16, 16, 17, 17, 23, 21, 23, 32, 32, 39, 36, 36, 36, 39, 53, 39, 48, 48, 48, 53, 55, 53, 55]
def r2sG : List Nat := [2, 3, 33, 3, 6, 20, 37, 6, 18, 20, 19, 49, 19, 20, 22, 33, 34, 35, 37, 38, 52, 37, 37, 38, 49, 50, 52, 49, 51, 52, 54]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 13
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd6128b22b2b6305ca542467e8e5b9c1a7e36a1b879ebcb456cf22bba674ff7545c3790925a81e5cb5888469216ea88c3045e3732
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67ede695259661eed3963660d127b801ee236d2b7b10d1578a0322b61c
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000f00ff000fff00ff00000000aa00aa00a000a0ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa00000000aa00aa
  | 0, 1 => 0xff00ff00f000f000000000ff00ff0f000f000f000ffa00fa00fa00fa55005500550055ff00ff00550055aa00aa00000000a000a000a000a0
  | 0, 2 => 0xff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x63882d5510625a90416b94820a5aa41896e53104b6a988c1214831256aa20c41520c494298e31054c4188aa4188205
  | 6, 0, 0 => 0x188312d4c41882b6818831058c4188286310620b58c460c416010620b94062082d5010620a55e620c416
  | 7, 0, 0 => 0x620c415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe83fe0ffffe0003c7138647f407f00f1fce1f142894223c713e6700007cce
  | 0, 1 => 0xffffe1f00001fffc380c783f8fe7cfe0e3b0663fffe0cc7c71000078e270c8
  | 0, 2 => 0x7ffffcce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe27fe5ffffe2110cb344227f107f20c9f8c5e14a2d566ccb34e270000140a
  | 0, 1 => 0xffffd5e80001deecd81ce87fdfefefecd32c763ffffafd4cb3442200640040
  | 0, 2 => 0x7fff9c4e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
  | 4 => 1
  | 5 => 28
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5b474cfa
  | 5, 0 => 0xeeabfc54d4f725afa5e2e6eba52812d9a22b8d0ea0dd3c669b722c7597275602936795648f1cbef18e416875848b82117c80eb0079d197a0701bb13c68111a2b63f25c0d53ff0dc35276fd384eae918e4e2c26c53e5066413b9052d42ce3c599288066f3272081ff25046dbf0174c22d
  | 6, 0 => 0xf150752ed8f9f269d1cd36f1d0a1e235bf98b147bef1a836ba2e0454aaf62263a5e2e6eba3f876e682092a6e6e21827567d0cec255bbd1f444608fe23ed527902932dee32659db282352f7d6199d11721249c6e811927a610ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010000000004000e1000002840000c010000008400000e101003004040000000000184040000002000084070080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xc6ba49a963885771256232543121
  | 6, 0 => 0xbbbbb44bbb2b42b2bb444b444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_57

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 33), (4, 20), (5, 37), (8, 24), (9, 25), (12, 28), (16, 20), (16, 24), (17, 25), (17, 49), (21, 20), (56, 24), (29, 25), (57, 25), (29, 28), (60, 28), (32, 33), (41, 33), (36, 37), (36, 52), (45, 37), (53, 37), (48, 49), (48, 52), (53, 49), (57, 49), (53, 52), (60, 52)]
def r1sG : List Nat := [1, 4, 5, 8, 9, 12, 16, 16, 17, 17, 21, 56, 29, 57, 29, 60, 32, 41, 36, 36, 45, 53, 48, 48, 53, 57, 53, 60]
def r2sG : List Nat := [33, 20, 37, 24, 25, 28, 20, 24, 25, 49, 20, 24, 25, 25, 28, 28, 33, 33, 37, 52, 37, 37, 49, 52, 49, 49, 52, 52]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [32010879112212]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 8
  | 5 => 146
  | 6 => 179
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe98767a4de40b583ba84c81f9edd756798e52c0470640f235d9c1c0904d089be
  | 5, 0 => 0x7dab303e7d57894379975e75788d02857517cdda74b91d226cbbb0a86c2f9d4960c210d259dc2d9658c2c6fd57395e095713995d5552437f5552196354f392c754f368ab54c5910752bfd07a4d6b76254855afce47f6ff16465eda0e45816c3d44afdd2a44512c7242e490e542d29a8941392adb40da7a233f6d7f3d3d06ba2c3c9d8fd83bb0bb333b520a7b35b560253413545f2d75a4bc2d5d269b2a2f97ce29d0e7162594ed48228ca40f2203b75d1ca8e448147a7c80144b2e1f13984eae123c07f610c8f0140fbb749a0f2f613b0e47204e0db01a610daff0450b8311020b48de8b0a105bd4098448750955c101051f618003f026fd0186dbfb00b386b0
  | 5, 1 => 0xe26d432fe236a178e1d7f0c0df852577de8cc168de47d385dcc22a69db463241d86beb13d7dfd7b4d6d46918d3af844cd31f757bd168bb2bd10a0a73cee006cbcd37041acaf58248c9fb638bc9a567f0c4a64b39c3f79baac36b884bc2cce36ec26e32b6c240d00fc1e21f57c087182cc086ee10c059166cbe9b0d30bbfaae96bb3e2c85b9e4b2ddb581ab2db54b6f22b153f9fcadeb1307abe1ec29ab7def33ab1db9a8a9df8752a73879aea6e58fe0a6694127a6597c81a4869feda467faa6a427ef359eb310729bb208479a94785a98f0ac0096a96a3f957eb20395646c7b9520014b8b84ec7a8a7c6c0185da192184546dd480145ab97f81ee867f1fce1d
  | 5, 2 => 0xfe7464b0fd0db40cfc87876cf99701bdf8e15cfbf71871dff6b9c127f52e8b6df1d89fc9ec9530f8ec27c7ffe8004a91e6adbb8ce619ae35e6175f70e3e339b9e31164fce28d6eb0
  | 6, 0 => 0x5ee01e1c5cb0fdbf5b9ff6d759e07bb9595dcf5f5864bb4f56955d3e546d31604c65983e4c06e7864b29f2c94a751f1f4779459b470002204637ada745ab9a48456c2c50449839e44441741444099ede43e2c35c43bf601d43bc545e438ca306437d8b7f42e5c3df4287132741fb7eb641cda7124149bbcb40a3b3863e0a75e9390efd913848117737bbfe183537f89934ff152134d6177a332976b232624a783159427d2eddd8cb2de2902e2d3836de2c9b71eb2c3cc13329aa03b1256e45e7243b9df42329fa6321232dd11a653ca61944d73e18e97c3c16bb6d7315d43e8b13e1957a0fc4edaa0f85a7b30ef334200af9e00c04c36f20018aaa500182928b
  | 6, 1 => 0xc1ca31ebc164af82c13e1e8cba5ee3dab9c634cbb9bca21db79a6cebb70e598cb67a6c83b61bbbcbb4e69fc1b2b79cd3af7648c1aeea3562ae1a988cad8e852dac092051abd57362ab5134f3a9550c6ba5e25b979f558bab9ed5c82398c15e149852f4fe9816f00697d0469897443339947c0080928b07269132a11390b5a53b8e58c91a8b84ec7a8b7f2d768a4c3b80857113ac856ec4e78268ca738228175680cc67217f346c797d0dd7437c198fe07bdf91897b80e0d17aa3c06379d2025a788d0285782e51cd7276daf270235e056ed843656cb46a0c6b5f37666b3e973e6a82152d6a00ee966921a5eb6877815a67f9105866096fec64c593d561c1332d
  | 6, 2 => 0xff343c92fd3c3506fc3f9204fc32b63ff908b37af71871dff6b9c127f68c5e80f66afed4f62dadc8f4a6a8c5f4610fc5f3ab496ff34c98b7f256cf10f21735f1f0f73589f09884d1ee30414eebdda1e5e8976192e7ad1545e72101e6e7146636e702f0b4e68852d7e5b63f85e4f948cde3c1d732e23bf65ce236a178e1c2782edff51e1cdf966d64db02d8fadaa42842d8d4ca31d857ce59d7f91da1d614e71ed5faf238d5b63666d2cb44decee006cbcd133ccaccb48c12cc7a8dbbc9ca4074c96b8fbcc7902569c208d707
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db673a5c7a323d1d6788d0285782e51cd6921a5eb6888f6dc653667d8433ec291390efd9130ead9672f8f29321944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000003330000033300000cc00cc00cc00cc02222222220202020cc00cc00cc0000030300000303000008888888888888888000000033333333
  | 0, 1 => 0x88884444888844473330000333300008888888844444446222222222220000cc008800cc000003333000000003333c0c0c0c0c0c0c0c1111111111111111
  | 0, 2 => 0xc0c0c0c0c0c0c0f333000033300000cc008800cc00880303020203030202044444444444400033332222000000000000cccc0000cccc033003300330033
  | 0, 3 => 0x888888888c8c8c8c000000033332222c0c0c0ccc0c0c0cc303000003030000cccccccccccc0003333000000000000c0c0c0c0c0c00002222222222223333
  | 0, 4 => 0x8888888800000000000333000003330c0c0c000c0c0c000303030003030300cccc8888cccc888a222000022220000c0c0ccccc0c0c0c3332000033320000
  | 0, 5 => 0xcc88cc8800000003322000033220000c0c0ccccc0c0cccc000111100001111cccc0000cc0000033333333000033330000cccc00000003333333322222222
  | 0, 6 => 0xc0c0c4c4c0c0c4c7333333300110011000000000000cccf33322223333000000000000cc88cc8b030303030303333c0c0c8c8c0c0c8c9111111110101010
  | 0, 7 => 0xcccc00000330033003300000c0c08080c0c0808000000011111111cccc0000888800033330003333300038888cccc8888cccc000222200002222
  | 0, 8 => 0xccccc000ccccf333333330303030cc00cc44cc00cc44033002200330022ccc0ccc0ccc0ccc33333333000011110c0c0c0c0c0c0003300330033003333
  | 0, 9 => 0x8888888b333222222222222cccccccc88880003232303032323030cccccccccc00cc03322332233223322c8c80000c8c80003333333333333300
  | 0, 10 => 0xcc000000cf3333300330033000000000000cc00cc003000300030003cccccc88cccccc8b3333030333330304444444400000003333000030300000
  | 0, 11 => 0xccccccccc8c8c8cb333333033333330cccccc00cccccc033333232333332324444000044440000000000003030303c8c8c8c8c8c8c8cb333303030303030
  | 0, 12 => 0xc8c8c8c8c0c0c0c330033333300333300000c0c00000c0f322332233003300ccc8ccc8ccc8cccb333333333303330cccccccccccc888b333333333223322
  | 0, 13 => 0xcc88cc00cc88cc00101010101010101ccccccccccccc0c0011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe1448f41c1448d40e0c10c40e2c1014141448140e0c10840e18284406080804
  | 5, 0, 0 => 0xe382893ea382890279438e062442871c0c09750e3829d02a1c7140241438e0270829b3414c8150e3828930a14488220142812e4402872c1448150e38a9402a1c705124d490512048a871c084105
  | 5, 0, 1 => 0xe382a510a1ca8902454715120402a81c2539050e144814ca1c7082e414d85040402870a6409151c14c8100a6cd0902414d9a0a24629b0e1528150e3828148a8c2894401438542048a8740144815
  | 5, 0, 2 => 0x1c1409c00a18289020143a30a0912871c1568850e1410822a3828210014d8706080a870a2512c50e1448422a38289080143ab0a080a871c0cc8150e1448c22a382891801490e0a080aaa0a240a95
  | 5, 0, 3 => 0xe3828960aa02894e45438e2a080a870a2409150e1441722a382882e01490e0a2442921c1409750e1568822a1c7031231578512048a89024088050eb828202a1c2940245438502708a8e0a500805
  | 5, 0, 4 => 0x1c0c48100a1da050405470512059a871cb40905361c28210a397850405438202408a871c14c8851c0809000a14481220151920a25129b340c48150e382b202a1c2b1024543a30a88ba871c1410c5
  | 5, 0, 5 => 0x50382824ea487090241473b0a253a87741448152438a8902a1d6812045438e0a30ba870a25cb85366828202a1c7056e05490e0a2512871c5448856c3828902a1c715025d438312048a870a080b55
  | 5, 0, 6 => 0xe8c4a220a487052805438e1205f2871c140bd50e8ca8944a397851221472f0a04ba87122081151c2441000a1c097204547012e4002871c14a0850e3828838a1c3051221471a0a24628e0a253bc5
  | 5, 0, 7 => 0xe3818202a1c2ad024547055a0402871c14c8c50e3a18508a1d18528894282024402c21c144815366828910a6cd05025d438e0a060a871d0048150e141017ea1c2a5024547054a0402871c156815
  | 5, 0, 8 => 0xe144818ea1c709184163070c140a870a2441151c1448800a156812201400706080a071d144815541c28202aa07054e5d438e1206229b0e0809050a080807ea6828902d54d870a0862871c640905
  | 5, 0, 9 => 0x72f0a2512871c242105
  | 6, 0, 0 => 0x501c74a0a25838e0b3048160e38281105d801b0e141015501c7051205a5871c1410160e38282020183a31c14a0160e38282029d874a5e1448160e382c91205838e34240906361c705040583a31c240906901c7051205800746144a25
  | 6, 0, 1 => 0xe8c70512058d871c144886361c705025d838e0a244516001c7050421438e120481160e3a8051205838e0c144816001c7051211438e0a080a26001c70512314705120404f6501c2890245940e0a2408060f387051205a6871c144816
  | 6, 0, 2 => 0x397851205438e0a240d46001c4812045438e0a24400600384812001438e0a240b560f4c705120583d21c1448860e382812e0183ca0a2409161d28289020180071c1409c5001c3051205438e861448860e382814e5d83b41c144816
  | 6, 0, 3 => 0xe382d9122183d81c1448160e38281445d801b341448150e382897205a58e341448160e682890245838e0a240d760e8c2890245918e0a2408068c1c70512218d8e341448160f587051205838e0a240d56961c7051221a5871c140976
  | 6, 0, 4 => 0x1c2890245400e0a2408050e3828902fd83dc1c1448160e384811041838512e40916361c7053205838e0a240bc6501c705040580281c144a750e382890245838e0a240db60e1448122a5838e0a240da60e39d85120580071c144175
  | 6, 0, 5 => 0xe384814e41800512048805541c705120583a31c141016361c70902418705120403f6361c705123180071c0809050e3a5050405838e0ab448160e3828902b18705120488060f742890245ae8e0a2408060e1448122e1a3071d0c2816
  | 6, 0, 6 => 0xe3ac890241b0871c144816c01c7051205838e12051106be1c705120583c30c144816541c2890245a3071c1448468c1c709024183de1c144816501c705122194071c1409760e38d05040583855a2409160e38481200183d21c240906
  | 6, 0, 7 => 0xe38d05122183dd1c1528160e38d05025d838e0a0809160f7470504058d871c1448160e8c705122183a31c1409760e1448110458705120440060e3b1851205b1071c144816001c709104140071c04b9050e3a5051221838e94140976
  | 6, 0, 8 => 0x963828902018385120488060f482890245a90e0a2408060f0c28902458385120539161d0c2890201838e0ab40916001c7055a054d870a240916363828902018d87ba144816001c2820245400e0a0808050e3b205120591921c144816
  | 6, 0, 9 => 0xe3b3051205838e94144a260e382891045838e0a04b9160f747051221838e0a2445b60f74705025d8d871c0c4816501c709024180071c1448850e39585120580070ab409150e382890395a3070a2409168c382890201a5870a240916
  | 6, 0, 10 => 0xe8c7151205b4871c144816001c2891045400e0a244005001c2812e45438e5c14481600382812e01438e0a240e860e3828202218385b22409161c16c890201838e0b9c48160e8c70512898385120511161c14481440180121c144815
  | 6, 0, 11 => 0x3e60a2409160e3b5851205838e0a240ea6
  | 7, 0, 0 => 0xf487051205838e861448160e38289029d8d871c144816001c7050405438e0a240886001c2890245400e0a2408050e38289024583dd1c144816001c7051205438e341448160e8c705120580071c2409050e3a505120594071c144816
  | 7, 0, 1 => 0x71c144885001c705025d438e0b6448160e382890289a3071c144816961c7051205838e0a240806
  | 8, 0, 0 => 0x71c144815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa800f20fc00a12f8387327404a12f800d20d400732771500057ff
  | 0, 1 => 0x72d772afe0ffc073220ea7327700a12f800fe0a83fd3cd4268cd88ea
  | 0, 2 => 0x2c32bd9fe0fc00a12f810d30d4048cd88c0ff2a80001f003f5ed07c7
  | 0, 3 => 0x73277dd00057d5d3dd4272c02bc0fffffc0fe0a800d3cd400732773f
  | 0, 4 => 0x732200001e003ed30d4202c22bd8ff2ffd57207700d3fd426f20ff00
  | 0, 5 => 0xf32a800f20ff00d3fd43f00d002afe0f800fffa83f01f0000fffff15
  | 0, 6 => 0xd3dd42efffa8c2000003fff2ffc0000573dd3cd43fd3ed4378cd8822
  | 0, 7 => 0x57c05ed07c02c22bd100000eafe0ff00fe1ffc173f773f0120015
  | 0, 8 => 0xdf03ffffffc26a1ff83a5e007c5f3efc3efffa82a2c32bc0a12f83f
  | 0, 9 => 0x5715ff2ff15fffff00f3cf726ffff838f32ff3df20f700ffffff8
  | 0, 10 => 0xd0007ff2f83800007c70c103c1ff2fffdffcffe68cd8800fe0fc00
  | 0, 11 => 0xfffff37ffefffeff2fff8ffefff78c088c000003d9f3ef737ffcfc26
  | 0, 12 => 0xf3ef426a1ff83f0030019f32f838f3eff3fffffc3efffffd5fffff3d
  | 0, 13 => 0xf32ff380c108c8fffffe60cd00c2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0205c88fdfa000f9b83770205000f9b8c88c4623773315000fdfa
  | 0, 1 => 0x3403310fc8fffa377ceef3773315000f9b8fc80200cbcc466c88ccea
  | 0, 2 => 0x3433b99fc8fffa000f9b8cbcc466c88cceafff02050370005fff0647
  | 0, 3 => 0x3773b9d000fdfacbfc4673403b98ffffffffc80200cbcc4663773315
  | 0, 4 => 0x37702050340004c88c4623403b98fffffff3403310cbfc467fc8fffa
  | 0, 5 => 0x3770205340fbb8cbfc4670000000fc8fbb8fff02050370005fff3315
  | 0, 6 => 0xcbcc466fff06470000000fffffff000f9b8cbcc466cbfc467c88c462
  | 0, 7 => 0xfdfafff06473433b99000cceafc83310fcbfffb37733150370005
  | 0, 8 => 0x3770205fffc667000f9b8fff0647cbcfdfefff02053433b99000f9b8
  | 0, 9 => 0x3110fff3315fff3315ffcf776ffffbbd377fbbdfc8f772fffffff
  | 0, 10 => 0x370005fc8fbb800004423430201fffffffffcfffec880000fc8c662
  | 0, 11 => 0xffff777ffcfffefc8fffafffffffc88ccea0003998ffff777ffcc666
  | 0, 12 => 0xfffc667037f9bd0030001377fbbdfffffffffffffffffffffffffbbd
  | 0, 13 => 0x340fbb80000888fffffffc880442
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 108 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 108 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 108 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 108 then wireAt i else 0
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
  | 4 => 5
  | 5 => 130
  | 6 => 208
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9771a80f1d89fc962c297204d84520f3b7266e9
  | 5, 0 => 0x63418e25628b588d61c1332d5ffc3f905d9b48db59e07bb959b14e03592662d7571c48d55507004654a84f8e53b285e75288e54a5275278050b2909e50442788456c2c504441741443e2c35c43039db142f70c72426b12b741fba8d241fb7eb640fdbce53e34dade3a63ed503a18a1123a053c98395f422e38e83da238a1b82a34ff15213159427d30ead967306431562f7217c02f349eed2ed5ee352de2902e2d3c8642285a2086255aeae3231217161dfaa2761a653ca61a09808216d8fd211642569813640794130556dc11e8375211defc6011209ddf0d8218a10d64d72808b46d510743171b067e0ae304d972d2031b25530182928b00a02388000d6ce7
  | 5, 1 => 0xf875437af68c5e80f62dadc8f4eff3a7f4bc1a41f15e3fc4efce870cee30414eec24d236eb82f204e3c1d732e3b33c7fe335c3d3e1de198bdfdd0702de2e4f85d97596b2d4063ec3d2b01556cdcd228ecbc1de76c9ca4074c96b8fbcc53527fcc2f3be63bfcd030dbc60b320b673a5c7b638308bb05f40aaaf7648c1af589e78a9742632a50cae9ea4353d8fa4086f5da3edf0de9db7f1b39a69739a97e650a6930ae5019158140991300540908fbf909003ac318de1080a887adca88296806c7e98dc417e4549697a661b09784a9092782e51cd77668221762a5d3f73388c6770d8fffb6c33a8ed6a00ee9668b0a12066ad73996621603a653667d863ff03c6
  | 5, 2 => 0xffaad520fb19ee34
  | 6, 0 => 0x43693baa433ec29143008fa741fba8d241b06599413f45b7412fc6e540bda86c3f7c887d3b801f0539c39dbf399ca66b393df5b336487f01358d480d34e41ba7343d686b33054d3b327c7d04327939dc31a0703c3191ecb130ead9672f8f29322ec86fcd2e2278742dc3c7bc2d299f7e2b5fa7332962e93a285a2086270d52a326460bbe25a9ce3524ef5045241d2fd823b7f5d71ddbc15e1bde04401acbddc71a81b71a1a404ce9195f74301886e88916d8fd21163e719b145db8a313fb8a60124c7d47121598db120450360b8b0e640afefb0509449fd608f8b39005cb228a05b71bd005304ddc03b5e5e901fcf090019f10840165ceae0112603d000d6ce7
  | 6, 1 => 0xa05639b79ff788ff9fbd8aa89f9677639dbc80f79ad404d699574d21987c09cd938a29819360afdc92bc0a0791ef9728913005408e72be008cff9f0a8c7e9ded8b14505d848fb5f9817645f381357f027f6599de7dffc10e7d1812c87bac8feb7a1ea62279bff56a794d838577e3282076ade485761bee36747577fd744bcd4e7445d9ac704f405f6e66862c6c68815369393e0e6888f6dc674d25b66711cf2a66c80b756685bbcb653667d8648c8d735f542ded5f3e9b105e540abd5c2c0a365a663c115636ac8654a275ab535cd48d523d81b051b16e514e47719d4e2ffb6d4d74c1dd4a9ddf6a499f19ae494068f648cb8ba9473ecbde44460e5c44265af9
  | 6, 2 => 0xed04c123eb0c2bfdeaf3f0adeaadceb4e8865fd0e822043fe708ad03e6a9fc4be6804f56e66f4d47e5537acfe37bfdece335c3d3e2065f60e054aec2e02f146adff5a6efdea8d90cde4e3a7fde3cdcf9dda09adcd8b6a7a5d5fe33e3d59c4180d4547410d3b21256d3798aa9d210ff83d1df93b0d1191397d0da2292cf0e756bcc9e836fcc3269eecc003137cab9a254c99fd69fc7d0788ec7ac3e4dc7a5af52c771c7d6c72d62cfc5ba9f02c57e2f84c50133acc497efddc2be4c71c2a4578bc0e48d2fbe2129a2be12207eb750cc4db6ac893fb673a5c7b4d3ee5bb479dde1b0b46aeca980142ba7305970a6e0c42ea6821376a4d17b18a3491945a323d1d6
  | 6, 3 => 0xfffcab18fdf10938fbdcfa7dfb7e49c5fb534a36fb439ac1fad67edcf2500e80f204cb47f0bdfbf4f0bb3d21ee3f4a8eee343dd0ee1b43fdeda83993ed448ad2
  | 7, 0 => 0xe8865fd0d3b21256b479dde1938a29818cff9f0a66c80b7536487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10805100a10022010000420200018405a020900000841000001c202003004000005080800c9100000822000002840000070800000000100108202000184000000001000c0101000042000000000d08071008000000042192402c52108059242100c10c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300820
  | 5, 0 => 0x3c989339a64b2246c0c47b9a86216a4a0c4398a4
  | 5, 1 => 0x5d0ec3a60cab9b2a1a4a44671238845b2299accd
  | 5, 2 => 0xd8ec628eea4d97b25923b92b4a4cc4e0c8bd890
  | 5, 3 => 0xa39a932989b98cc22dc95c4c9539b93512449af2
  | 5, 4 => 0x93
  | 6, 0 => 0x2116931084618ee2112431d97b108c5926a22484
  | 6, 1 => 0x2248423cc42256e6908465d562118c339a42198c
  | 6, 2 => 0x61086330d72588c6288662529bd98c611cd610c6
  | 6, 3 => 0x8cd89210e4231296318a2112c310867359161184
  | 6, 4 => 0x212f06458c990c92208632489490ec6912e69c86
  | 6, 5 => 0x498c663233530e42248c6312b3308993084224c9
  | 6, 6 => 0x49a3363184230c433166
  | 7, 0 => 0xc6308c21084
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 146 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 146 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 179 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 179 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (7, 3), (4, 6), (4, 20), (5, 37), (7, 6), (8, 10), (8, 24), (9, 11), (9, 25), (42, 10), (15, 11), (43, 11), (12, 14), (12, 28), (15, 14), (46, 14), (16, 18), (16, 20), (16, 24), (17, 19), (17, 25), (17, 49), (23, 19), (21, 20), (23, 22), (56, 24), (29, 25), (57, 25), (58, 26), (31, 27), (59, 27), (29, 28), (60, 28), (31, 30), (62, 30), (32, 33), (32, 34), (41, 33), (42, 34), (39, 35), (43, 35), (36, 37), (36, 38), (36, 52), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (48, 49), (48, 50), (48, 52), (53, 49), (57, 49), (58, 50), (55, 51), (59, 51), (53, 52), (60, 52), (55, 54), (62, 54)]
def r1sG : List Nat := [0, 1, 1, 7, 4, 4, 5, 7, 8, 8, 9, 9, 42, 15, 43, 12, 12, 15, 46, 16, 16, 16, 17, 17, 17, 23, 21, 23, 56, 29, 57, 58, 31, 59, 29, 60, 31, 62, 32, 32, 41, 42, 39, 43, 36, 36, 36, 39, 45, 53, 39, 46, 48, 48, 48, 53, 57, 58, 55, 59, 53, 60, 55, 62]
def r2sG : List Nat := [2, 3, 33, 3, 6, 20, 37, 6, 10, 24, 11, 25, 10, 11, 11, 14, 28, 14, 14, 18, 20, 24, 19, 25, 49, 19, 20, 22, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 33, 34, 33, 34, 35, 35, 37, 38, 52, 37, 37, 37, 38, 38, 49, 50, 52, 49, 49, 50, 51, 51, 52, 52, 54, 54]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 43
  | 6 => 282
  | 7 => 772
  | 8 => 289
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd77aa43998b6f3580df2899f
  | 5, 0 => 0xf915a6f5f82eac73ec2f4af3eb31eab8e98e8e6ce66532dde067d8c0de61ae49d380e6f7d2007e2bc932898ebc8263eab89fdbe7b7676d94b4def542b495568aa4dfe77fa2c26164a1aca7a3a08a055b9df439009d8eedea99bd0b2a8c2550a97a10e38d78eea3686b46a50a672834a664561d9c62653e376038a4df4da254604a7ddeee42544c5441ff581737ffed662730b198264306421a3c328517fdf7ab0ff96bf1051e2e3004674300
  | 6, 0 => 0x3f25fd303e9801773c6629d53c276f4c3be654c73b6c5d693b6b2d463b3a508c39149a7f38ca7199388cacc035f6102c35b2c10c333c467d32eafe2c3209c3cc313c1fa4313b8def2f5c021d2f19cddd2d4ce9c52bedc5d12a7230182a081f1b298c2afd26ed46ef25b7e23024a436b3220e161920f51a821f159e9d1e6218d31d4a39ee1c9c5d091aace10f1a04d9fd19f0853419af0e9619ac14831515303f1374ab171253ceee11f4231b114bc57f10f67c0110cab8c4108d56fb0f79b8030f47b66e0cde84390b7126830a3edfed0922416a0889d267085d023007c45d500776336f06f786ca0665a223056d72ec0543d99f03c9efc20321150100bf18a7
  | 6, 1 => 0x7c2cfebf7bcc9cb179f1ee447552131674d433ae745170c374297a2b7424a3e4713453707133a2b26f4b48b56c70ac436a4412eb6930cedc68938c7167f852f766bf861a666677fc6653eca7665075416640782b65fcb67365bc40d064f19d8a62ef45bf605add075f1c9e2a5dff2b7d5ddcf8c95d78b3585b92744d5b1d881859df37c559617a5858f311275803963e55fba6e955f28404553af82f541d3785531a038451b244394ffc86634d7af3f24c90da9e4a8b106d4a484ad2497e0663495571e848facd01483d2c2847b065f846c7d47c4634ab1e457a831344fd82e444b5f23c4459c9ea43ef7951429cee4742410deb420b5b72417a81cf3fb9c1a7
  | 6, 2 => 0xac9ab39cac5cdc97ac4dc567aafdb8a3a8ca7341a827425ca7ffa70ca79a5bf6a7972264a6b34128a67354d3a6000287a5e48862a54f341ba3f5b9c9a3c2f93da1ca3707a0c6eeada03bbf51a0050d549f51878a9e4115379d2f31d69bcdb18699bd0b2a99b2782697a784889693276096053d6d9556583193ca2cf293bb99a092a960438fe31f1c8ec156718e8fa2cc8e54373c8d8b937a8c95ff338c4842408b76f56d8a65e23c8a34f76c89789290888405bd885c0db587ddfdd88755af51854e1d108459466c844fec7d843161b5841c519984075be382fa1174823172d881e51e227fea7edb7e5dc07f7dcaccc77d8764d97cf92a927cb131b67cb0de5c
  | 6, 3 => 0xedb5bad5ece0d81feccbf33dea58708dea05bfe9e80fd085e771bc43e74469afe6b6a718e61ea7a8e4dd538be4110bebe3637c56e2a5be22e254ebf9e20e08e5df008f5fdecedbbadd8c5503dd82b20adae60b48da9e7aa0d6e4557dd4d1b38dd4c6893bd42f64bed4080751d3dc439fd33df79ad2f6bc70d1f19c95d1de03e0d1cedd2bd0a5958dd057efc7cdbbce3fcd997d95cc2be02acb294a92cadc2f4bcab22979c99e8a81c897af97c7f6f96fc703f850c68dd1f6c65baeabc325c5fec1dcf752c1b2349ac172dba0bae3eb25ba170c41ba04a7adb98347cab6de4355b69f1060b5f7c26cb38ab6d4b2c42d7bb2a00218aeeb558bae4cf411acd3d68d
  | 6, 4 => 0xfe7464c8fe15c63ffbb3c4f7fab503d2f94acfaef89f5afdf668d9aff63ab8fff5e29066f58e6d09f4be49f6f47d59d8f3b04063f3613bbcf306458bf2839d4ef1d39cfff0e140dbf079dccbefb60743ef7540d7ef5f1dbdef4a02bceeb193b9ee70be08ee0f29d1
  | 7, 0 => 0x1182c6e91157991f110084d010c79138109959ad103915950fe3bfab0fe2f5fd0fb668330fa701a80f78e0f80f5e8c8c0f47b66e0f27162b0eeac9300eabbbcd0e66817f0df1acdb0dd55dce0d4e55230d4b6ee40d48f5a40d37803a0bf1fbec0ba8a9e60b70e1e80b66943c0a6f545e0a5133e10a4a18090a3edfed0a0d2c4809f0a3aa097f425508c04d1d089d45b60895d519083591010821344b0814753607c644650749dc20073325e006e0c14b06d1977a05a6943005406a460533fba605197825050cdc22043d33b904089742036514f10351243e030e9c2002f6c71502d338cd025a493c01dd076b015f40100105986200bcc8890069d0220010041b
  | 7, 1 => 0x255eaa5025492096252ce78025044d2724bc32c9244f7a0a2405f5cc23450ca422a39c5a224318f121f5914321c06e8b21883b5721701c682161cccc213b829920e5768320b45b6820b14afe20319d792014b8841fbbaa661fa3ca1c1f904b671de93ccb1dd645d51d64beba1d2962ec1d1a31a91cf060ab1c8242da1c5f3cfa1c4478291c0feb111be8573c1bb028501b5aa7ce1b57338b1b4c561d1af5031e1a0a201f1a0397ba19d6e25419af0e96196c97d4195e483818f4e10a18b26e22187a62a6181b6ec8180be6e4170706f515bf0bfb15613a26155737d0152b3c7114eee25d13f695b113ed3cbe13ac2e7a138177d51357233a12678564123727b5
  | 7, 2 => 0x3e209aba3e14a8d93e098a5f3e066e433ddba7eb3d5db2783d2434913ceaa2313c7bdb083c0909523b3a508c3a57310839f7320a38df4483382d8f77371fff31371be0213705812c36c90eb03666efa435823129355a85df3532e67c348ee9a3345c4899340e40b133e033d933536a97333fecef3326806b328aacd0316e3c8730e763cc306caa7b302c87ea302a0ae3301c9a442fd90f922f0840502ed106232ddbe4da2d7eac952d4ca52a2cfd4cb22cbfb75d2b3290202b18b8892ad101ba2aca669f2a8f35402a7ffae22a71985b2a5af2ea2a469d8529ebd86a29c9501129c7eff62920d6ee290c466228b7dffc2773e4862730f4cd268316fa25fd7cc6
  | 7, 3 => 0x50d342885040d64c5014bae04f5a6fd74f0945814e8e6f4a4e8393474e7a72fa4e10be834defa2b84deb64974da171e74d4c66a74cc68be54ca85c534c35789e4bf1bf454bef9b8c4bc432324b5abdb94acd49174a4cbebc4a08d0f84a04c69849693c0a493851864910e1cf489636af4887d5014861424c4808953047a969a6473f79c8473a6d9246ba48254697f60b469151e1467e11b746373f9e4634668345eb319d459ded53456621344561370c432e5ede42f9159c42e4851042a5c7fd424c735b4224a1e64208476141f305b641d93827419fa15540e06b1a40b04b79405380cd3fbcee743faa646c3f73c4e33f6527fd3f36e8fe3ea34f7a3e94301c
  | 7, 4 => 0x655c4e5a6555e603652e1b4b6452eb0d64499c7663965c2862ef45bf62d6318562bc2e5c62b4f35b6245d47961db2acb617b542161546abb6098d66d605add0760222eeb601407685fdec53c5fa624535f6459b65f1e84675f04a3105e97fd325e88f3ec5dd275755d97f1e35d8ff6bf5c4617e25bb9c0fe5b212d615b1b4a615b04eb6c5ab8a9c85a63a30b5a1effc559cc2a8659a1e07958d6963f58acce975874c9ef5830b88157db40a85710d068570cca1556d76f9056c28bb9569c48aa5679d04355e2aca6545cd2795396465d53878570537ad37252dfc42352bc8da352084b2c52083abf51ccfdab51c4dc1350fcb6f250fc017750f4e59f50d58166
  | 7, 5 => 0x82dab29782c9e5be82b0af5c8232e66481c08e9b80c6784c806943d1804f9fa37fda735e7f8e9d3a7f348d087eb814087e9f37be7e2fc5837e230f757e1ad5ed7d6f894a7d6e9ad67bde17317b103aa8795b686a78db4aa878b944807836797477ae613577496a09768b9554760b27767588598474fb6bb774f44fdf7440dbf174391d8f73ff5c9c736c3eab73372e1872dc9b3e72d87a347157a24671541dde70827fab7050cc06703bd3726ff442ca6f2dc9df6eec8df16ed13d906da404a86c873f416c3bd3fd6c195fe56ad9b6196ad5748f6a75398c6a161b4269b46fdc699d812667d44f0c6767de4a6739e7116724a55566f87fdc66bb724e65df9c01
  | 7, 6 => 0x954a07bc94e8795694726a86946f1f6a9400e2b093a98caf934ff48a93384e8a92dc81ee92db4d9f927b06c791f26bdb90eb9e8f90312b62900c104f8ff3586c8fdfe3ad8eff01518ef1cae28ed3aa658ecc8e8d8e6302838e4b49138e26e5f78db72a9c8cbb13f68c50b03d8c13567c8bfbe3e68be58ad68bc6b8af8baa2aad8b9aefbc8b90331e8b793b1c8b277e8b89c7447a899d86de8931b317888b0dc687b698fb87a82a1f879112a4870c485c86eeafff86bb989c865f7def865a602686453eb985c3ded685b1d8b385721f6a8569583985646c2b849fcae6843161b5841371a884075be383e19bc5838cae8a8387f403833dca2283079e2782f3bceb
  | 7, 7 => 0xa7752a14a76b4f4da73a9fe2a721479da70aed3fa6b0199ca5773f25a5669223a54714f0a53f8738a4a82a3ca3bde632a3731f65a333f748a1fee3aaa1c22db6a1b636a0a18ed7a9a0eca533a0c6eeada0c6aa12a0ba2447a093d74aa07e67409fd92c0e9f67cab99f62f4729f487e6f9ed42a8b9e4ff7719daa7bcd9d78660b9d4e037f9d3df8079d1c0c8f9cc95d1e9c926e6c9c8e5d689c8ac0209c72a3fe9bea9eb89bda45ea9b9703f59b6f9ad19a43ff8699b2b20c9996391b991a12f19897bb25980f33cf97e3684197b291b39747c8749736985896ed6b4b96d72ef996d01321964ecda7964c72dd96305e1095ef59af95c7433b958263799553881e
  | 7, 8 => 0xbdad5056bd9624e0bd5c6ceabd197d31bd012136bcfe4169bcf80b4bbca4c4f0bc6f13e9bc29ef1dbb05c3b9ba11faf3b9c476c0b9b16abcb9645222b9238bb6b881a6f5b87a7005b86683b3b802dc33b7a8f6efb763de43b758a4ccb737b8cab72f4b60b61a2cefb57ac8adb46a988ab442d94eb4122ae2b40a363cb34d471eb3156a73b2a312aab2a00218b299699db1a29070b1200722b10ed706b0e9a2f8b0e0351cb05f3adcafa392a4af78aea8af5aa227af552038af4a1baeaf2bc6ccaf0603d3aedd696eaedbeef0aea16477ae45eeb5ad0bd023ad0806d3ac2a5629ab49c28aab28cf69aaf7e2b6a9c34916a9925c3da9818b2da8ca7341a82101fb
  | 7, 9 => 0xd5a576d8d57fac65d51f7162d4f171c4d4c51439d4468e80d40806fed39eec29d2e4209ed20b4d0fd1debf45d1c7e360d18f4277d130e37ad10ff778d0a665b9cf73c5f6ce6a62a9cdfbffc3cdebb28ecdaa44eccd2585cccd20b155ccffafb3cc4309eccae7dc61cabe2c2bca7074eec9d34933c9c45eccc928a34fc91fbe5dc8e2cba9c8da031cc76aca4fc6af14d6c5f87b2fc5c197f6c5a7e8ddc532c1fdc51c6308c4f17c22c4dff209c47ed87dc44c184fc3e5b604c368bb42c3583e79c2daf057c2c898d9c245b8f5c1b2349ac16eae9ec15f40bec1438dfbc0df4715c0c437dac091d8acc0033078bf851e63bf1f539ebf12365abeab9042be274891
  | 7, 10 => 0xecf958ccecb91f5fecb12c2eec99ef6dec1d97a3eb2fc48eea90c059ea5edef2e9f1eafae97f9331e8cf8ba4e843adcfe7bd6f55e77177a8e6ed781be6e489dbe542f83be529538ce4ae5858e4a90531e4966ad9e46b7003e40d1f0ae38f2d78e38d9811e2f73a11e2dcb27ae2cbffe1e2ca9982e27b5cc0e200ad7de1d5d790e1b9431ae17a3a08e14d27b3dffb111edfce5343df99d6a4df51b9fedf0bc77bde91cd35ddea6151dd22f5f6dcf7f3d9dcc898cddc79da45dc0b8b92dbff3966dbebde8cdba270bddaf3b57ddab10399da34e9b4da1a3f7ed8df48fdd852b343d809fbf4d7fb9027d73f0427d734ab98d6de9e40d69eb6ddd698d3ddd5e6dcbd
  | 7, 11 => 0xff86098aff46578cfedd3cb7fe813061fde47742fdaefc54fd676c26fd3ce5b2fbdefb6afb964055fb88fb78fb84f944fb3e6e67fb31eed1fb16a3affaecaee7facfb439fabde7d5fab0dfb1f9c44b15f98d80d1f93a5051f90e8f31f8d9e37ef85b0967f82e5cddf7c43d1bf7813a1af6fb34a4f6d76149f670f085f65316f9f62cdb18f5d4c644f5b05a26f57ec026f5471d38f53d07daf4f34cebf4d2a7daf4b303e2f48e01d5f4211c37f3f82decf3733036f2f55546f2c6f385f25261f5f1cfaefdf1ce1097f17526c4f136cbbdf100029ef0d31038f0a4ef4bf09b91ceefa703a7ef7db586ee587cc0ee2ae944ee04b134ee0296c1ed7b3b92ed35b18e
  | 7, 12 => 0xfffea3a6ffa45b0bff99db15ff945926
  | 8, 0 => 0x335495453265f7993069bd2d30452eee2d2b64b72c9d909e2c8c60822ad2a9b42aa950482a5066c528a5bcb427a4a97826c74c062595651925029ba324c639ab248349f222f2b39020bd10b42085ba6f204508b51eb180c41d291e511d0c61251c4478291c1a73291c1160c61b9b06e31ae554351a51558f1a3039c4196939d218ed5c0818b98c20180f157b16ed244d15303b88140ddc3212d88d17122bc8a911c9fc5911b6e00f106602d20feca8e60f1c517e0ecd7e060e9187990d4c5b2b0cf6d6570c11c00d0bedd9ed0b5d6d290a9f6c030a5133e10a4a180909c8d28f0907828d08cb2a3507a3890606940e5505c078cc0544cdf601dd076b01737d88
  | 8, 1 => 0x6afb3f026a75398c6952e2d968f8c50e684ad96a679b211f664b1a33644d152063e020e4619f6a4560c081b760364b426013f4555c6c86d75c5597f65b8a9b545b1760205a0f56b158bcfd2356713ef955e7a0d65514da2a53fc1e265325690852b23514526f455b516466395123e019509cfade50429db54f85907a4f1c75a54ed13bb34cfebf194cae6cf64c8d80f44a258bc548a30f4847c093684541e84844aae8624433319843cb0728438a01154307780a41e4c453417604ab40fd5c89409f8ab43f1911403cc117773c8ae61d3c5cd0913c05e1c63a9cdd1a3a2919be39a4d20d392a12193913ae5c3889bf72387f886f36fa74a8352ef43834bd92e3
  | 8, 2 => 0x9ddb52d89dc6e8679dc0a26d9d717a869c31e4e49b0e758499661cd898a6ec6897de4ccf95cb9afe95546bd094ea215094dbd1b4923c767590dec3a29094369190761323906c6bd98f95124e8ed4acb68e3118c78d8425078d29a2818c27a7848b607f798b33f1af8b1d15ca8ae474e188c8f86088c3fb85881c49d6877f470c86ac8c488513d73f84fccbd184135e9583b31a7d83199136824f20f6816c4ed88112770580b18522801c3ae380067e947c3a52057ac3e1087a98c0657a076bf278e4f5a2779b444e770282c0764d3db573be14ec73a4843a7278be2071cfa26f71801e4470227bd6700149d46ea16f056cd46e566cb455396bf5ec266bee9c07
  | 8, 3 => 0xdb4ac3addae1e332dab6ff36da067d68da025fd3d7a6873cd6494dafd6363344d4034cd6d35f5289d358ca24d2b37aa2d0ab1f49ceca0d03ce63f497cddc3d11cbbcb7cecad7f953ca965058ca93785dca86cefdca5896e9ca1e5d15c98e47ffc87c4895c634e73dc5825014c33bcbb0c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc088584ac026c9e4bfb0bb14be769f18be620e8cbd880469bab4727aba11faf3b9a45e1db9653685b93140c9b8db3bf4b806c79fb7f96484b1f1f8aeb1838f47b0b06ff8ae08364cad7136f2aba7945fa8fc3611a8aceb64a64e8b36a5ef21d7a4c92733a38fee89a0c6aa12a0bdc985a08ce91fa039bc459deb9d43
  | 8, 4 => 0xfffdfc59ff0a3806febb539efe96364ffc4e4806fab21684fa359d84f9d0f0ddf9a8b337f8ec2452f87f3071f7a272fef75ba0adf6b22f67f63e7977f42e45c1f071128bf05ab396f029aa86eb7d2b56eac36ef1e95ac8b5e7311744e6c3db03e6527f1ce62388c3e5685c65e3412cc1e2760958e2182b15dfcb65f5deae0fc1de53bb01
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc02871debc1d1430b40748eeb03b1c5fa42346309437159c8f8b65ae77cbd1824e31041e46d957713e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0ffffeeeee00000000fff0fff000000000aaaaaaaaa0a0a0a0fffcccccfffcccccfffafffa00000000ff00ff00ff00ff00a0a0a0a0a0a0a0a0
  | 0, 1 => 0xaaaaaaaaaaaaaaaa00000000ffffffffffffffff00000000f0f0c0c0f0f0c0c05555555555555555ffff0000ffff0000ccccccccccccccccaaaaaaaa55555555
  | 0, 2 => 0xfffa0000fffa0000ffaaffaa00000000fffeeeeefffeeeeeff00ff00fffffffff0f0f0f0f0f0f0f000ff00ff00ff00fff0f0f0f00f0f0f0ffff00000fff00000
  | 0, 3 => 0xffffffffaaaaaaaaaaaaaaaa00000000fff0fff0fff0fff0aaaaaaaaaaa0aaa0fffffffff0f0f0f055555555aaaaaaaa0000ffff0000ffff0003333300033333
  | 0, 4 => 0xf0f0f0f000000000000000000f0f0f0ffffafffafffafffaaaaaaaaaafafafafa0a5a0a5a0a5a0a50a0a0a0a0a0a0a0aa5a5a5a5a5a5a5a5f5f5f5f5f5f5f5f5
  | 0, 5 => 0xf0f00000ffffffff000fffff000f0000fff00000fff05555555550505050ffff0000fff00000fafafafaf0f0f0f0fafafafafafafafaffffffffa0a0a0a0
  | 0, 6 => 0xffffffff55555555ff00ff00ff00fffff5f5f5f5f0f0f0f0505050505050505000000000fff0fff0000f000f000f000f5555555555505550f0f00000ffff0000
  | 0, 7 => 0xffff0005ffff0005ff00ff00ff00aa00ffaaffaaff00ff00ff00ff00ff000000f0f0a0a0f0f0a0a0ffffffaa00000000f0f0f0a0f0f0f0a00000000055555555
  | 0, 8 => 0xffff0000ffffa0a0aaaaa0a0aaaaa0a000000000fffafffaff00ff00ff00ff555555555555555050ffffffff505050505555555500000000aaa0aaa0aaa0aaa0
  | 0, 9 => 0xf0f0a0a0f0f0a0a00000000ffaaffaa55555555ffffffffffaaffaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f5f0f0f0f5ff00ff00ff00f000ffffffff00550055
  | 0, 10 => 0xff00ff00fff0fff00f0f5f5f0f0f5f5f0000fffa0000fffafffffffffff0fff0f0f0f0f0f0f0a0a000ff00ff000f000f00ff00ff00ff00000505050505050505
  | 0, 11 => 0xff00ff00ff00ff0fffff0f0fffff000000ff00ff00ff00aaccccccccecececec00550055ffffffff0f0f0f0a0f0f0f0afffafffaf0f0f0f0f0f0f5f5f0f0f5f5
  | 0, 12 => 0x555555555f5f5f5fffaaffaaffaaffaaaaaaaaaaffffffff00000000aaaaaaaaaaaaaaaaaaafaaafaaaaaaaaaaaaa0a0f0f0f0f0ffffffff00000000f0f0f0f0
  | 0, 13 => 0xffffffff0000005500ff00ff00ff00f0f0f0f0f0f0f0f5f50000ffff0000fff0ffffffff00050005000000005f5f5f5f55505550555055500f0f0f0f0f0f0a0a
  | 0, 14 => 0xffffffaaff00ff00ffa0ffa0f000f000f0f0f0f0aaaaaaaaaaaaafafffff0000ffff000ffffafffafff0fff0fff0fff0aaa0aaa00005000500050005
  | 0, 15 => 0xff00ff00ffaaffaafffffffffafafafaffffffffffff00000055005500550055f0f0f0f0f5f5f5f500000000ffffaaaaf5f5f5f500000000fafafafaaaaaaaaa
  | 1, 0 => 0xffffaaaaffffaaaaffffffffffffaaaaffffaaa0ffffaaa0ffaaffaaf0a0f0a0ffffffffffffff0000000f0f00000f0fffaaffaaffaa0000ffffffffff00ff00
  | 1, 1 => 0xff0aff0aff0aff0afffff0f0fffff0f0ffff0000ffffffffffffffffffaaffaa000000000000ffff0f0f0f0f00000000fffffffffffff0f0ffffff00ffffff00
  | 1, 2 => 0xffff0000ffff0f0ffffffff0fffffff0ffffffffffffffaaff55ff55ff55ff55ffffffaaffffff0000000000000000ffffff0055ffff0055ffffa0a0ffffa0a0
  | 1, 3 => 0xfffffffffffffff0aaaaaaaaaaaa0000fafafafa00000000f0f00000f0f0f0f0fffffafaaaaaaaaaaa00aa00aaaaaaaafffffafafffffafaffffffaaffffffaa
  | 1, 4 => 0xfffffffffffafffaa0a0a0a0f0f0f0f0ffaaffaaffa0ffa0ffffffaaffff00000000000005050505ffff5555ffff0000ffffaaaaf0f0a0a0ffff555500000000
  | 1, 5 => 0x5555505055555050ffa0ffa0ffa0ffa0f0a0f0a0f0a0f0a0ffff0000ffffaaaa00000000000f000fffff0000fffff0f0005f005f005f005ffffffafaffffaaaa
  | 1, 6 => 0xffffffff0a0a0a0aff55ff5500000000ffff5050ffff50500000000000005555ffff0a0affff0a0af0f0f0f0f0f00000ffffaaaaffffa0a0ffffaaaa00000000
  | 1, 7 => 0xaaafaaafaaafaaaffffff0f0ffff0000fffffff0ffff00000000000000ff00fffff0fff0ff00ff00aaaaaaaaaaaaffff0f0a0f0a0f0a0f0a0f0f0f0f0a0a0a0a
  | 1, 8 => 0x5500000055ffffffa0ffffffa000000000fffff0f0ff55ff55ff00ff00f0f0f0f0f0f0ffff0f0f0f0f0f0f00000000555500005555f0f0f0f0fafafafa
  | 1, 9 => 0xaaaa0000aaaaaaaaffffffffffa0ffa0fffafffaffaaffaaafafafafaaaaaaaa0000000f0000000fffaaffa0ffaaffa0ffffaaaaffff0000aaaaaaaafafafafa
  | 1, 10 => 0xf0fffffffffaaa0aaa0fffffffffffffafaffaaffaaffaaff00ffff5555ffff5555ff00ff00ff0fff0fff50ff50ff50ff50ffffffffaaaaa0a0
  | 1, 11 => 0x550055a0a0a0a0aaaaaaaafffffafaf0f0f0f0f0f5f0f5f0f5f0f5ff00ff55ff00ff550f0f0f0f0f000f005555555555550000ffffffffffffa0a0
  | 1, 12 => 0xaaaaaaaaaa00aa00ffffffff000f000ffffffafaffff0000ffffaaaaffffaa00fff0aaa0fff0aaa0fffafffaaaaaaaaafffffff0ffffff00fffffffafffffffa
  | 1, 13 => 0xffff0000ffff5555fff0fff0fff00000ff00ff00ff55ff5500000000a0a0a0a0ff0fff0fff00ff00fffffafafffff0f000000505000005055555555555005500
  | 1, 14 => 0xfafafafafffff0f000000000ffffffff00005555000055550000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60301004030501044030201004
  | 5, 0, 0 => 0x3010f000e501130f180e51b0305010f50d03010b0750113091a1950d010f07185171601090050d1503010050d0314130f5030201130f50a1309081250a0111090b50210010900503010f070e50d03010c0b50a010908075
  | 5, 0, 1 => 0x314130f0e5021701090050d0301000b503010c0f0e50d01130b1850d03010f225051001090450d010f001850d0109211950d0301200b51f0301131e50a0113090850111090f1950301130b0e50d031d010450d0301131c5
  | 5, 0, 2 => 0xd0325010050a0111090450d03011e0050a0111092450d0a01092350d0a0921125011309081950a0109210e50d0301130450a11090f1250d0301200f5
  | 6, 0, 0 => 0xd0a0113092460113090f2f0e60a010904070e60d2e0113090f60113090f2d0e60a0113092c0e60d1d0109041962b0113090f0e60a012a09000e6000a0113091a50a160129090060d0301130f1e6280a1601130960d031d01130b60d251001090060a27090f12266
  | 6, 0, 1 => 0xa01091e07386370a1601130961b0a27090b1261001090f070e60a012709242660d0a3613090f60d0a013509346160113090b1960d0a0904071260d032501130f60a1413090f3360d0301130f3260d0a011309316011330090b0e60d0a13092c1260d0a2a0900126
  | 6, 0, 2 => 0x2100113090f61f160113091960a160113093460d0a0113094360a130904120e6090f0712190e6420a0113094160a020113094060d3f0113090f60a012709042660d0a3e3b090f6280a3d01130960d0a3c090b0760a3b090f120e63a0a013b090f63a0a0139090f6
  | 6, 0, 3 => 0xa13091e123860d031d010c0f60a4c1601130960a1601134b0960a3c13090b0e60d0a014a090f60d0a491309046480a0113090f60a1601090b076470113090f0e60a0113091c0e60d2b0113090460a160113094660a0113090f4560d0a4413090f60a01130908386
  | 6, 0, 4 => 0xa13090f520e60a0127090b2660a25020109006280113091e1960d030129130f60a1d0109040e6000a0111090f50d0a13090b5160a020113090b60d010900501960d0a01090b4f61b0d031d010f60113090f194e60d101413090f601290900190e60a0113094d386
  | 6, 0, 5 => 0xd0a01092150d0113090b2d60a5713090b0e60d2b0113090b60a0153090f0e60d011309241961f0a1601090760d0a3e13090b60a01090f560e60d0113090f556170113090f0e63a0a0113090b6540d0301130f60d0a3c53090f60a050113090460d29090012196
  | 6, 0, 6 => 0x37011309411960113090f5b1960d0a01090f5a60d0a5901090060a01090f074e60a0501090f2661f0a0113090860a021d01090060d011309041960d0a0158090f61b0a0127092460d0a53090f1261b0a0501090460d0a4913090b617160113090f60d0a090f56126
  | 6, 0, 7 => 0xd090b07121960a0161090b6060d0a0109240760d100113091c60a0113090f0860d0a5f13090f601090b07190e60d5e0113090b60d0a3b090b1261001090f000e60a011309005b61b051001090f60d1001090b0760a013b090b0e60d0a13090f5d60a01135c0f0e6
  | 6, 0, 8 => 0xd011309671960d0a36090f0760d176601090060a5713090f0e6100113090b0e60d0a0113092c60d1d1001090460a010900500e6480113090f1961b0a0501090b60a011309081e601130965196460d0a0113096360d0a4913096260a020129090060a0111090f266
  | 6, 0, 9 => 0x370a01130965616011309001962e0113090f0e65e01090f070e60d01200934196280a13091e1261b27090f121960d011330090b6000d03010f0750a01090f075b60d0a0900501260d0a0120096960d250109001960d0113090f2f60d0a01090f6860a290900120e6
  | 6, 0, 10 => 0xa010965076460a011309040e60d170113090b60a16013b090f60a160139090f60d0a0111090f61b0d0301130f60d0a130924126000a0113090850d031d010f0761f01091e071960d5e090f0712613090b12190e60d0a3c13090460a011309240e60a0139090f0e6
  | 6, 0, 11 => 0x370a1309411260a160113090460d0a4c01130961601090f071960d0a1309041266b0a0113090f60d100120090b61f100113091e60d030501130f60130090f070e6280a1d01091e60a0113091e6a6480a01090f076000301130f0e50d0a0109043260d25170109006
  | 6, 0, 12 => 0x1b0a0111090f60d0a1d01090460d100109000b60127090f192661f0113094d1960a090b07120e61f13091e121960a16011309386020113090f1960d0301130f406031d01130f0e61b012709041960a0113091e3860d1001090f2260d0a016d090f60d0113090f6c6
  | 6, 0, 13 => 0xa3c090f070e60d0301130f0b60a0113090b4e60d2b0113091c60d010904071960a012009340e60d0a1309671265713090f190e60d0113092c1960d012a09001960d0a0109007066f0a0113090f60d0a13090f6e6101413090f0e60a250109000e60a011309670e6
  | 6, 0, 14 => 0xd2e0113090b60d5e01090b0760d100113090461f0a091e071260d0a090f075160a0201090f0760d0a3c13096261b0127090b1960d0a7201090060d0a2009341260a710113091e61b0a0127092c60d100120090f61f0a0113091a60a2516010900602170113090f6
  | 6, 0, 15 => 0x161090f196060d0a58090f1261f0d0301130f60d0a1309621260d0a3e090f0760a1d75090f0e601130904190e60d0a3e53090f60d0a0113097460d730113090f60a0158090f0e60d0a1d01096763a0a01090f076000d03010f0050a011309620e60a050113091c6
  | 6, 1, 0 => 0xa13090f510e60a0113090b5b60a01090f4f0e60d0a49090f0760d01090f072f60d0a0113090861b0501090f1960d031d010f0060a7613090f0e60a1d0501090460d130904121960d0a3c29090060d01090f072d60d0a01092c0760d0a3613090b60d1d01130f186
  | 6, 1, 1 => 0xa010924070e60d0301130f0e60d0a090f4f1260d0113091c1960113091e193861b0a2709041260a591601090060d1001091e0060a0113090f776000d0301130b5
  | 7, 0, 0 => 0x1b0d0a4913090f70d0113090f7c1970d0a017b13090f70d0a0113090f7a70d0a017913090b71b0d0a0109040770d0a66011309647280d0a011309047000d0a2909001260d0a660178130970d0a0113090f3871b0d0113090b19700280a0113091e61f0113090f190e71b0d0a0113092c7001b0127090f196
  | 7, 0, 1 => 0x7d0d0a3c13090b7000113090b190e61f0d13090f121970d0a3c2913090f70a01090f0b070e70113090f07190e70d100113090f0e71f0113090f1e1970d01090f07221970d0a2013090f127140113090f190e70d0a13090f34127660113090f190e70d5e0a0113090f70d0a133b090f1270a0113090f460e7
  | 7, 0, 2 => 0xd0a1d0109000b70d0a011309007c70d1d100113090b7480a660113090f7800a0113090b0e70d0a3c13090f0070d0a13090f461277d1b0a0127090f70a01134b090f0e70d0a01090f072670d0a0113091e3870d0a7f0113090f71f0d0a0113090b77e0d0a0113090f7000d2e0113090f6000d5e01090f076
  | 7, 0, 3 => 0xd13090b12196860d0a013b090f70d850a0113090f70d0a140113090b70d0a090f0b071270d13090f07121970d0a840113090f71b0a1d01090f0e70a66011309000e70a59160113090f70d100113090f1e7830d0a0113090b7000d0a0113092460d011309650f1970d0a0113090b8270d0a810113090f7
  | 7, 0, 4 => 0xd2e1d0113090f70d0a01090f078b70d0a011309650077e0d0a0129090070d0a0113090b8a77d0a0113090b0e7891b0a0127090f70d0a250113094077d880113090f0e71b0a050113090f70d0a256601090070d0a134b090f1270a1d1413090f0e7870a01090f070e766160113090f1970a011309650f647
  | 7, 0, 5 => 0xd0a0113090460d88900113090f70d0a01090f003270d0a8f0113090f70d870a090f071270d100113090f3270a66160113090070d870a0158090f70d13090f12190e70d011327090b197540a0113090f0e7000d0a3613090f68e0a0113090b0e70113090f1e190e78d0a0113090b0e78c0d0a01090f077
  | 7, 0, 6 => 0x1f880a0113091e70a012a13090f0e70d940113090b1970d0a1d0120090f700370a011309416000a0113090f5b60a16012913090f70d930a0113090f70d0a0113090f9270d910a0113090f77d0d0a13090b1271b0a011309040e70a13090f120e6470d0a2501090f0070d900a0113090b70d25100113090f7
  | 7, 0, 7 => 0x1b0d0a01090b0770a0113090f0e2671b0d0a130904127280d0a0113090b71f0a01090f070e70a160113090f0077d0d0a0153090f70d0a710113090f70d960a01090f0770a0113091e000e70d0113090f4d1970a011309650b0e70d0a013513090b70d8e0a13090b1270d13090f1e12197950d0a0113090f7
  | 7, 0, 8 => 0x8c1f0a0113091e70d9b0a0113090f70d0a1d0113090470a13090f0b120e70d8d0a01090f0770d0a13091e001270a0113090f9a0e70d990a0129090070d870a01090f4f70d1d01090f071970d0a01090f077c70d0a2a13090f1270d980a0113090b70d0a160113090b70d0a3c13090f8b70d970a0113090f7
  | 7, 0, 9 => 0xd870a0129090071b0d0a0113091c7890d0a01090f0770a01090f078a0e7860d0a0113099e70d0a250113090b7000d031d01130f60d0a0113090b3270d019d13090f197000a01090b070e60d0a13090f12267001f0113091e1961f0d0a090f071270a1401090f070e70a01139c090f0e70a6601090f070e7
  | 7, 0, 10 => 0x16113090f190e70d050113090f1970d0a0113090fa370a661601090f077000d0a090b071260da20a0113090b7870a13090f120e70a0113094d0b0e70da10a0113090f70da00a0113090b70d0a0113090b2c73a870a0113090f79f0d0a0113090f70d0a0109650f0778c0a0113090f0e70113090f190e607
  | 7, 0, 11 => 0x8c0a160113090f71b0d0a1d01090470d0a090f07120e70d0113090f041970d0aa50113090470a01090f1e070e7a40a160113090f71f8e0a0113091e7960a0113090f0e700011330090f0e600480a0113090f60d0a0161090f2670d0a13090f128b77d1f0a0113091e70d0a090f078a127000a01130965646
  | 7, 0, 12 => 0x1f0d0a0129090070da80a0113090f70a02660113090f780280a0113090f7000d0a2501090060d0a1d012a090f70d0129090f071970d0a016113090b700160113090f196860d0a0113090b7a70d0a0113090f70a570113090f0e70a0113090fa60e71b0a0113090b0e7000d0a011309676890d0a3c13090f7
  | 7, 0, 13 => 0x280d0a6601130971b0d0a13090b127420d0a0113090b71f0a13090f120e70d0a3d0113090b70d0a011309242670d0a0113090fa970d0a1d01090f267001b0a27090f1260a01090f07220e70d0113090f401970d0a090f1e071270d0a1d01091e0071d0113090f190e70a0113090f7c0e70d0a01090f074f7
  | 7, 0, 14 => 0xd0a0113090baf70d940113090f1970d0aae0113090b71f0d0a3e13090f73a0a660113090f70a0113ad090f0e77d280a0113090f7890a0113090f0e70dac0a0113090f7000a160113090060d0a0113090fab7aa0a0113090f0e70d0113090f193870d0a66012909007540d0a011309047000d0a012009346
  | 7, 0, 15 => 0xd10012913090f78e0a160113090f70d0a251d0109007000a13090b120e6870a013b090f0e70db10a0113090470d0a2501ad090f70a160113090f7c70a13090f07120e71f0a13090f1e1270db00a01090f0770d0a090f0722127000d0a3c090f0760d0a013513090f71b0d1d1001090f77d0a160113090f7
  | 7, 1, 0 => 0x1fb00a0113090f70a160113ad090f70d0a0113090f4e70d0a012909000e70d0a0113090f3370d0a011309042670db50a0113090b70d0113090f19647890d0a13090f1270d017813090f1970d0a0113090fb470db30a0113090f7001f0a01091e0761f0d0113090b1977e0d0113090f1970d0a3c13b2090f7
  | 7, 1, 1 => 0xd0a0501090f077012913090f190e7800d0a013b090f77e1b0a0127090f7280d0a0113091e70d0a0113090fb971b0d0127090f1970d0a01090f07b870d0113090b07197b70d0a0113090f70a011327090b0e70d660113090b1970d870a3b090f1270d880a0113090470d0ab60113090b7540d100113090f7
  | 7, 1, 2 => 0x1b0d0a1d01090b70d0113090f19bc70d0a1327090b1270d0abb0113090b70113090f00190e70d0a0113090f2c71b0d0a3c13090f7370d0a6601130970a940113090b0e7000d0a0113096260d0113090f501970d0a3613090f8b70a0113b2090f0e70d0a011309ba0f70a0113090b0e3870a0161090f070e7
  | 7, 1, 3 => 0x800d01090f071970a0113090b0e6477d0d880113090b7000a1601090f0760d0a13b2090f1270d870a01090b077000d01130904196be0a0113090f0e70d2913090f121971b1f0a0113091e70d0113090b190e7983a0a0113090f70a25020113090f70dbd0a0113090f70da20a0113090f7000d0a0158090f6
  | 7, 1, 4 => 0xd0a01090f073877d0d0a3613090f7001b0a0127090460dbe0a13090f1270d0a0113090fc271b0a0113090f0e7540d0a0113090b70d0a01090f07c170d0113091e0b1970d0a250129090070d13090f00121970a01c013090f0e7000a3c13090f0e60a1d01090f070e7800d0a0113090470d0a011309bf0f7
  | 7, 1, 5 => 0xa0127090f2661b870a0127090f7001f0a0113094d61f0d660113091970d8e0a011309047001f0a13091e1260d0a660113093470d0113090b411970d2e0a0113090f70d5e0a01090f077000d0a13090f516000a020113090f6000d0a01090f4f60d0a01c313090f77d0d0a0113090471b0d0a01090f327
  | 7, 1, 6 => 0xd0a0113090fc77870a0113090b0e70a0113090f040e70d0a6601090b0770dc60a0113090f7370d0a011309417003a0a0113090f6890d0a0113090470d0a660113094670a13090f120e6070a0113090f0ec571b0a160113090f70d0a0113090b2671f0d0a01090b0777e0d0a01090f0770d0ac40113090b7
  | 7, 1, 7 => 0xd0a3c13090f9e78c0d0a0113090b70d140113090f1970d0a0113090b8b70d880113090f8b7860d0a3e13090f70d0a01090b078a70d1d01090f001970dc90a01090f0770d0a590113090f7800113090f190e70a0129090f070e71f0a0113091e3870a021d0113090f70d0a6601134b0970a011309c80f0e7
  | 7, 1, 8 => 0xd0a01090b070e71f0d0113091e1970d0a011309653870d870a13090b1270d0a0113090fcb71b1f0a0127090f7000d0113090f2d6000a5713090f0e60d0a01090f07bc7000d0a0113092c60d0a13090f041270a0113090fc10e70d0aca0113090f70a0113090f400e7370d0113090b197000d0a012a09006
  | 7, 1, 9 => 0xd0a011309413470d0a13090f12c171b0a660127090f70d0aa50113090f70a940113090f0e70db00a013b090f70d870a01090f5670a0113090f0e7a70d990a01090f0770d0113090f8a1970a660113090e6477e1f0a0113091e7000d0a0109040760d0a29090f071270a0113090f0e3870d0a8f01090f077
  | 7, 1, 10 => 0xa017813090f0e70d0a1d1413090f70a7f0113090f0e71f0a0113090b0e77e0a0113090f0e70d0a13090f123870a0113090f9e0e7001b0a0127090b60a0113090f1e3870d960a0113090b7ce0d0a0113090f70d870a0153090f70d0acd0113090f786b00a0113090f70d0a011309cc0f71b0d0a011309247
  | 7, 1, 11 => 0xa140113090b0e70a660113090b0e70d8d0a0113090b7000a013b090f0e6480d0a0113090f7011309650f190e7880a01090f070e70d1d0113090b1970a0113090fcf0e70d1d0113090f2d70d0a3c13090f0b71fc90a0113091e70d0a0113090b6970a1d01090f0e607480a0113090f7c70a01090f070e267
  | 7, 1, 12 => 0xd0a13090f126470d0129090f001970d0a7813090f127d00d0a0113090f71b0d01090f071971f0d0a660109077280d0113090f1971f0d0a13090b1277e0d0a13090f1270d0a13090f9e1270a0113090b070e70d012013090b1970a02012913090f70d0113090b34197000d1001090f0760d0a01090b41077
  | 7, 1, 13 => 0xd8d0113090f8b70d0a011309650b70d0113090f221970d0a1d01090f0470d0113090f411970a01130965000e70d0ad40113090f7000d0a3b090f1260dd30113090fc170db10a0113090f70d0ad20113090f70a0113090f500e7890d0a0113090b7c90a0113090f0e70d0ad10113090b70d160113090f197
  | 7, 1, 14 => 0xdc90a13090f127990a0113090f0e71f870a0113091e7000a011309040e60d0a0113090f2670d0113090f321970a2913090f120e70a66160113090b77d0d0a3c090f0770001090f07190e6000d5e0113090f60d870a013b090b70d0a9413090f7c70d0a13090b07127d50d0a0113090f71f0d0a0153090f7
  | 7, 1, 15 => 0xa0113091e0b0e7000d090f07121961b0d100113090f7370a0113090f387000a0161090f6060d0a1401090f0770d0a011309004170d0a013b090fc17830d0a01090f0770a13090f00120e7d60d0a0113090f70d1d1001090f0770d0a13090f50127800a01090f070e70d0a160113090070d250113090f197
  | 7, 2, 0 => 0x540d2b0113090f78d0a01090f070e70d0a0113090bd971f0d0a3c13090f7370d0113090f1970da40a0113090f7d80d0a0113090f70d0a0113090fd777d0a01090f070e7001b0a0501090f60d012913090b1971f0d0a01091e0770d990a13090f1270a160113090f0b7000d0a1309041260d0a13090b120e7
  | 7, 2, 1 => 0xdbe0a0113090b70d88be0113090f7000a0113091e3860d016113090f1970d05100113090f71b0113090f190e71f0a660113090e70d0a01090f07da70d880a0129090077d0d0a0113096270d011309000b1970d0a13091e0b12700100113090f0e68e0a01090f070e71f0d0a0113097c70a0113090b410e7
  | 7, 2, 2 => 0xddd0a0113090f70d3d0113090f1971f0a660113091e70db00a0113090b70a0109650f070e7000d0a3c13090b60d8e0a090f071270d0a1d01090b0770d0a13090b411270d0a3c13090f0770d0a01dc13090f70d8e0a011309627870a160113090f70d0adb0113090f7000d0a0113091c67d0d0a090f07127
  | 7, 2, 3 => 0xdae0113090f1971d100113090f0e70d980a01090f0770d0a1601090f0770d25170113090f77e0d0a011309047000d012909001961f0a661601130970db30a01090f0770d0a0113090f6971b0d0a0113096771f0a0113090f0e7890d0a0113096277d0a3c13090f0e71b0a1d0501090f71b0d13090f12197
  | 7, 2, 4 => 0xb70d0a01090f0777d0d0a13090f5170d0a1d0113091c7000d0a1d01090460d012013090f1970d0a3d0113090070013090f12190e6370a0113090b0e7800d0a0129090070d0a01090f410770d100113090f4070a0113090b0e607830a0113090f0e77e0d0a014b090f70a0113090f820e70a1d01090f000e7
  | 7, 2, 5 => 0x370d0a13090b1277d0d0a0129090070de10a0113090f70d0a13090f12827d30a0113090b0e70d0a2501090f0771f0a160113090f70a016113090b0e70d0a050113090b70de00a0113090f71b0d0a0127090470d0a0113090fdf70d0a01090f07b970a0113090fde0e70d990a013b090f7540a050113090f7
  | 7, 2, 6 => 0x800d0113090b197000a160113090b60dd30a13090b127ac0a0113090f0e70a660113090f4e77d0a13090f120e70a160113090f0770d0a0127090f267900a0113090f0e7890d0a01b2090f70d01090f0b071970d0ae30113090f70d870a0139090f7011327090f190e70d0a015813090f70d0ae20113090f7
  | 7, 2, 7 => 0x860d0a01090f0770d0a01090f07c271b0a01090f070e70d0a360113090f7280a0113090f0e70d900a13090f1270a012013090b0e70a0113090b340e7860d0a0153090f71b0d1d01090f1970d66011309001970d1327090f121970dbb0113090f1978e0a13090f120e70a1d0113090b0e70de40a0113090f7
  | 7, 2, 8 => 0x1f0d0a013b090f70d0a13090b341270a0113090f220e70d100113090f0b71b0d0a0113096270d0a0113090fd970a0113090f0e4e70de50a0113090f70a0113090f0e3370d0a0113090f4f70113090f190e647980a0113090f0e70d870a0113090470d0a0113090b3870d0a0161090f0770a0129090f000e7
  | 7, 2, 9 => 0xd0113090fe71970d5e01090f078a70d0a660139090f7e60d0a0113090f7540d0a0113091c70a250113090f0e71b0d011309041977e0d0a0113090b70a0113090f320e70d0a29090f001271b0d0a090f071270d0a5713090f0e7280d0a13090f1270d0a3d01090f0770d0a2013090b127540d0113090f197
  | 7, 2, 10 => 0xa090f07120e6541b0a0127090f7000d0a013b090b6890d0a4913090f70113090f0b190e70d0113091e00197860d0a3c13090f70d880a01090b0770dea0a0113090f70d0a13090f221270d012a13090f1970d0a0113090fe97980a160113090f70d0a0113090be870d0a66013b090f70d0a0113090f707
  | 7, 2, 11 => 0xd6601090f071970d0aeb01090f077000d1001090f0060d13090f0b12197370a0113090f0e70a25160113090f7001f0a1601130960d0a011309240f70dc90a0113090b70d88c90113090f70a012913090b0e71f0d0a011309047861f0a0113091e70d0113090f192671b0d0a0127090b71f0d01090f07197
  | 7, 2, 12 => 0xa660113090f5b70d990a0113090b70d17012913090f7d30a0113090f0e70d0aed0113090f70d0a2913090b1270a0113090f0eec71b0a0127090f267000d01090b07196860a0113090f0e70d0a660113090470d0a0113090bbc70d0a720113090f70d0a0113090fb870a011309000b0e70d0a013b090f0e7
  | 7, 2, 13 => 0x1f0d0a9401130970d0a0158090fc17280d0a1d01090f70d0a1309000b1270d0a0113090ff070d0a0113090f6a70d0a1d0120090b70def0a0113090f78c0d0113090f1971f0a1d0113091e7370d0a13090f1271b880a0127090f7800d0a01090b0770d0aee0113090f70d0a13090f126070d01090f078a197
  | 7, 2, 14 => 0xa012909000e60d2e0113090f3271f0d0a0113099e70df20a0113090b70d0a011309040e70dd30a13090f1270d980a013b090f70d0a660113093870d980a0139090f70d01090f07190e7f10d0a0113090f7860d0a13090f1271b0a13090f120e71f0d100113090f70d0a0109cc0f0770d880aae13090f7
  | 7, 2, 15 => 0xd01090f1e071970a012013090f0e70a0113090f340e7800d0a0113091c70a011375090f0e7000d0a010900506880a0113090b0e70a01133b090f0e70d0a1d01090f227000a0113090f4e67d0d0a01090b0770aae0113090f0e70a01090f070e6470a0113090f0ef377d0d8801090f0770d1d1001090f007
  | 7, 3, 0 => 0x540d0a01090f0771b0d2b0113090f7000d100113090b60d8e0a01090b077
  | 8, 0, 0 => 0xd0a1d0113090f408000d0a0113090f6471b0d0a012913090f8000d0a017813090f7800d8e0a0113090f8001f0d0a0113090b7007e0d0a0113090f7000d0a0113090f9e71f0d0a0113090f0780d870a0113090f1e81f0d0a660113090f87d800d0a0113090f80d0a0113090f0b418000d0a940113090f7000d0a0113090f3870d870a0113090f0e8
  | 8, 0, 1 => 0xd0a660113090f0e8000a0113090f000e7897d0d0a0113090f8000d0a0113090f507000dc90a0113090f7000a012913090f0e71f0d0a0113090f0e8001b0d0a0127090f7000d0a0113090b077541b0d0a0113090f8000d0a660113090b700000d0a013b090f60d0a660113090f078000d880a01090f0770d968e0a0113090f80d98870a0113090f8
  | 8, 0, 2 => 0xd0a66160113090f8000d0a0113091e0b7000d0a13090f001271b0d880a0113090f80d0a660113090f1e800800d0a01090f0771b0d0a0113090f268000d990a0113090f700000d0a011309046890d8e0a0113090f8000d0a2913090f127000d0a0113090b0e700000d01090f071960d0a0113090f070e81f0d0a0113090f1e8000d0a0113090fbc7
  | 8, 0, 3 => 0xd870a01133b090f80d870a1d0113090f8801b0d0a0113090f87e0d0a012913090f80d0a25660113090f8001b0d0113090f197001f0d0a660113097000d8e0a01090f077000d0a0113090b4177d0d0a0113b2090f800880a0113090f0e70d0a1d0113090f0b8007d0d0a01090f077860d870a0113090f8000df20a0113090f70d980a660113090f8
  | 8, 0, 4 => 0x7d0a0113090f0e7001f0d0a0113091e700000d13090f121961b0d8e0a0113090f800370d0a0113090b7000d0a140113090f700830d0a0113090f7000d0a0113090f827000d0a1d01090f0070d880a011327090f8000d1d100113090f700800a0113090f0e77d1b0d0a0113090f8861f0d0a0113090f8007d0d0a3c13090f700000113090f190e6
  | 8, 0, 5 => 0xd870a0113090f008000a011309650f0e7000d8e0a13090f127000d0a1d0113090b70d870a012913090f8007d0d0a13090f127000d900a0113090f7000d011327090f197008e0a0113090f0e7008d0a0113090f0e71f0d0a1d0113090f80d0a0113090f0e6080d990a012913090f8891b0d0a0113090f8000dd30a0113090b7000d0a0113090f8a7
  | 8, 0, 6 => 0xd0a250113090f7000d0a0113090f32700000a01090f070e6000d0a0113090f227000d0a0113090f4170d0a1d0113090f0e80d880a0113090f0b81f0d0a01134b090f8000d980a0113090f7000d0a160113090f7000d0a0129090f0077d0d0a011327090f8001b0d0a01090f07700280d0a0113090f7000d0a012013090b7000d0a0113090b347
  | 8, 0, 7 => 0x860d0a0113090f7001b0a0113090f0e70d0a251d0113090f8000d0a011309000b70d0a1d0113090f32800370d0a0113090f70d0a660113090f008000d0a012913090b7800d0a0113090f0b80d0a66012913090f800000d0a090f071261f0d0a0113090f008000d0113090f0b1970d0a1d0113090f1e87d0d0a0113090f9e81f0d0a012913090f8
  | 8, 0, 8 => 0xd880a0113090b70d880a0113090f078000d0aae0113090f700000d0a0129090061b0d0a0113090f0480d998e0a0113090f8001b0d0a13090f127000d0a3d0113090f70d0a0113090f000e81f0d880a0113090f80d8e0a0113090f0b8800d870a0113090f80d0a012913090f0e8000dd30a0113090f77d0d0a0113090f0b8000d0a016113090f7
  | 8, 0, 9 => 0x7e1b0d0a0113090f883800d0a0113090f800000d0113090b196000d0a01090f0b077000d0113090f07197000a011327090f0e7000d660113090f1970d880a0113090f0e80d0a25012913090f8000d0a0113090f4678c0d0a660113090f8801f0d0a0113090f8001f0d0113090f197000d0a012013090f700000a13090f120e68c1f0d0a0113090f8
  | 8, 0, 10 => 0xd0a660113090f7c8007d0d880113090f77d0d0a0113090f078000d870a01090f0777d0d0a660113090f8000d0113090f190e7837d0d0a0113090f81f0d8e0a0113090f8001b0d0a1d01090f7000d0a66011309007000d0a1327090f127000d0abb0113090f700800d0a0113090b70d880a0113090f1e87d1f0d0a0113090f8800d0a0113090f078
  | 8, 0, 11 => 0xd87b00a0113090f80d0a1d012913090f8000d0a0113091e0070d8e0a0113090f0e8000d0a012a13090f7000d0a0113090fe777d0d0a0113090f0e8001b0d0a0113090470d0a660113ad090f81b0d0a0113090f0b800540d0a0113090f7000d8e0a0113090b7000d0113090f1e1970d8e0a660113090f8007d0d0a0113090b7000a0113090f0e647
  | 8, 0, 12 => 0xd0a01090f070e7000d870a13090f127008c0d0a0113090f7000d0a0113090f8b7000d0a01090f078a700000d0a01090b07600870a0113090f0e7000d0a6601090f077000d0a13090f0b1270d8e0a0113090f1e8540d0a1d0113090f8000d0a0113090f2677d0d0a0113090f1e81b0d870a0113090f8001f0d0a01090f077000a0113090f0b0e7
  | 8, 0, 13 => 0xd0a01090f07227000a140113090f0e7000a660113090f0e7000d8d0a0113090f7000d1d0113090f197000d0a0113090f7c7867d0d0a0113090f8001b0d0a0113090b7001f0a0113090f0e70d870a0113090fc1800001b0a0127090f60d870a011327090f8000d0a01090f1e0771b0d0a660113090f8000d960a0113090f71b1f0d0a0113090f8
  | 8, 0, 14 => 0xa66160113090f700000d0a13090b1261f0d0a011327090f81b0d0a0113090f1e8000d870a013b090f77d0d0a1d0113090f80d880a012913090f8000d0a13090f07127000d0a011309650f70d960a1d0113090f800890d0a0113090f71b0d0a0113090f0e800000a0113090b0e6001f0d0a13090f127000a0113090f070e7001f0a0113090f1e7
  | 8, 0, 15 => 0xd0a0113090f4d7000d0113090f00197000d0a13090f1e127000d0a940113090b7800d0a012913090f80d99870a0113090f87e1f0d0a0113090f8000d012913090f1970d870a0113090f0b8000d0a13090f120e7000d0a011327090b7000a0113090f1e0e70d0a66011327090f80d880a0113090f0080d8e0a1d0113090f81f0d0a0113090f388
  | 8, 1, 0 => 0xd0a050113090f71f0d870a0113090f80d0a660113090f0b8000a0113090f0e6070d0a0113090f0e648000d0a019d13090f77d0d0a0113090f00800001f0a0113091e60d8e0a012913090f81f0d0a0113090f0b8000db00a0113090f7000d0a1d01090f0777d0d0a012913090f854800d0a0113090f8800d0a0113090f008000dbe0a0113090f7
  | 8, 1, 1 => 0xd0a0113090fc17000d0a0113090f4070d0a1d050113090f8000a1d0113090f0e700800d0113090f197000d0a0129090f0770dc90a0113090f1e800000a160113090f6000d870a0113090b78c800d0a0113090f80d870a0113090f078000d0a0113090f0470d0a0113090f0b0e80d870a660113090f81b0d0a1d0113090f8000a016113090f0e7
  | 8, 1, 2 => 0x7d0d0a0113090f8b8
  | 9, 0, 0 => 0xd8e0a0113090f77d0d0a0113090f7800d0a0113090f7000d0113090f1960d880a0113090f70d0a0113090f0070d0a012913090f70d0a1d0113090f70d0a0113090f1e70d0a0113090f0e7000d0a0113090b60d0a0113090f0770d0a660113090f71f0d0a0113090f70d870a0113090f70d0a0113090f0b7
  | 9, 0, 1 => 0xd0a011327090f7000d0a13090f126000a0113090f0e61b0d0a0113090f7000d0a01090f076
  | 10, 0, 0 => 0xd0a0113090f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb700bc2d1f85f07ff8f8f2ad0045000ff8fff2ad00450005d878d176e0260c8ff8e8e3ffe067088ff8fff2ad0045000ab090b3ff007ff00548784152e0220c8
  | 0, 1 => 0x5d878d176fc26cce000000152ffbafffffffffead0045000f48e843d2e062088a27872e8903d9331fff2003ffff80000ce0c8e338a0670885d878d024039c331
  | 0, 2 => 0xff82003fffc00000ff8f8f2ad0045000ff8f8f3fffc67cceab090b3ffffffffff48ff43d2e07a0f854f6f4c00ff800fff48ff42801fc0f07ff82003ffe000000
  | 0, 3 => 0xffffffffffc67cce5d878d0240004000ff8fff3ffe07fff85d878d176e026cc8fffffffffe07f0f8a27872fdbfc63cce000dffc00007ffff007171c001f98f77
  | 0, 4 => 0xf48ff428000400000000000001f80f07ff8fff3fffc7fffe5d878d176ffa6fcf54f784d52e3a20c90900090241c04c0656f786d5be3a33c9f6fff6fdbe3fb3f9
  | 0, 5 => 0xdf4000007affffff200fffff80007000dff000007fff8a27872e890059030fff2003ffe000000fd8ffd3f6e07e0f8fd8ffd3f6fc7ecfefffffffffe0670c8
  | 0, 6 => 0xffffffead03dd331ab090b3ff007fffff6fff6fdbe07b0f8a008702800058030000000152e03aff8007000c001f80007a27872e890059330f482003d2ff80000
  | 0, 7 => 0xfff200fffff80001ab090b3ff0067c00ff8f8f3ff007ff00ab090b3ff0045000f487843d2e0220c8ffff8f2ad0045000f48f843d2e07a0c80000000000398331
  | 0, 8 => 0xfff2003ffffa20c85d8784176fc220c8000000152fc3affeab090b3ff007ff31a27872e8903d9030ffffffead005d030a27872e8900410005d878d176e026cc8
  | 0, 9 => 0xb700902d1f84c06000000152fc3afcea27872fdbfffbfffff8f8f3ffe0670c8f48ff43d2e0620c8f48ff4fd2e07a0f9ab090b3ff007f000ffffffead03c5031
  | 0, 10 => 0xab090b3ffe07fff80b787bc2d1fddf37000dff000007fffefffffffffe07fff8f48ff43d2e0620c854f6f4c001f8000754f6f4c00ff80000027002c090381301
  | 0, 11 => 0xab090b3ff007ff07fff20bfffff8500054f6f4c00ff800cece0c8e37ae0670c8007070d52ffbafff0b700b02d1f85f06ff8fff3ffe07f0f8f48ff6fd2e07b3f9
  | 0, 12 => 0xa27872e891fd9f37ff8f8f3fffc7ffce5d878d176ffbefff000000152fc22cce5d878d176ffa6ccf5d878d176fc260c8f48ff43d2fffafff000000152e03a0f8
  | 0, 13 => 0xffffffead004503154f6f4c00ff800f8f48ff43d2e07a3f9000dffc00007fff8ffffffead03c50010000000001f98f37a2087228900593300b700bc2d1f85c06
  | 0, 14 => 0x152ffbafceab090b3ffe07ffc8a009003d2e07a0f85d878d176fc26fcffff2003ffff80007ff8fff3ffe07fff8ff8fff3ffe067cc8007000c000380001
  | 0, 15 => 0xab090b3fffc7ffceffffffffffc7fcfefffffffffffc5000007070c000380031f48ff43d2e3fa3f9000000152ffa2ccef6fff6e890041000fd8ffd3f6fc66cce
  | 1, 0 => 0xfff78d3ffffa6ccefffffffffffe7ccefff78d3ffffa6cc8ff8f8f3ffe07f0c8ffffffffffffff0000000bc000005f07ff8f8f3fffc45000fffffffff007ff00
  | 1, 1 => 0xab090b3ff1c7ff06fffff43fffffa0f8fff2003ffffbafffffffffffffc7ffce000000000003afff0b700bc2d0005000fffffffffffff0f8fffb0b3fffffff00
  | 1, 2 => 0xfff2003ffff80f07ffffff3ffffffff8ffffffffffffffceab797bfff03fff31ffff8f3fffffff0000000000000000fffff270fffff80031fff7843ffffa20c8
  | 1, 3 => 0xfffffffffffffff85d878d176fc04000fd8ffd2a40044000f482003d2e03a0f8fffffd3fffc66cce090109176fc26ccefffffd3fffffecfeffff8f3fffffffce
  | 1, 4 => 0xffffffffffc7fffe548784152e03a0f8ff8f8f3ffe07ffc8ffff8f3ffffc50000000000000380301fffa72fffffc1000fff78d3ffe0260c8fffa72ead0041000
  | 1, 5 => 0xa2787028903d8030ff8f8f3ffe07ffc8f48f843d2e07a0c8fff2003ffffa2cce0000000001f80007fff2003ffffba0f8007070c001f80037fffffd3ffffe6cce
  | 1, 6 => 0xffffffead1c45c06ab797bead0045000fffa703ffffd80300000000000018331fff2093ffff84c06f48ff43d2e040000fff78d3ffffa60c8fff78d2ad0004000
  | 1, 7 => 0x5df78dd76ffa6ccffffff43ffffc0000ffffff3ffffc5000000000000ff800ffff8fff3ff007ff005d878d176fc3efff0b000b02d1c05f060b700bc2d1c05c06
  | 1, 8 => 0x70c000000031ffff8f3fffffffc8000000152ffba0f8ab797bfff007ff00f48ff43d2e07afff0b700bc2d1f85000000872c000059331f48ff43d2fc7acfe
  | 1, 9 => 0x5d8200176fc22ccefffffffffe07ffc8ff8fff3fffc7ffce5ff78fd7ffc27cce000000c000000007ff8f8f3fffc7ffc8fff78d3ffff840005d878d176fc3ecfe
  | 1, 10 => 0xf07fffffffffe067cc8fffffffffffffcfeff8f8f3fffc7ff00fffa72fffffd9331ab090b3ff1ffff07ab097b3ff007ff30ffffffffffc670c8
  | 1, 11 => 0x380031548784152fc22ccefffffd3ffe07e0f8f4fff4fd2e3fa0f9ab097bfff007ff310b700bc2d0005f00a27872e8903c1000fffffffffffe70c8
  | 1, 12 => 0x5d878d1760026c00ffffffead1fc5007fffffd3ffffc4000fff78d3ffffa6c00ff878d3ffe026cc8ff8fff3fffc67cceffffff3fffffff00ffffff3ffffffffe
  | 1, 13 => 0xfff2003ffff98331ff8fff3ffe045000ab090b3ff03fff31000000152e0220c8ab790bfff007ff00fffffd3fffffe0f8000002c000001301a27872e890059300
  | 1, 14 => 0x152fc3acfefffff42ad0040000ffffffead005d331000872c00007bfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb00fc3f3e87f0fffffffc001000044f04ff000000000400d939d4001000044fe6c6ebffeffffbbfddffd40010000440000003ff0a7ff000003900000000040
  | 0, 1 => 0xd939d4363c06c4e0000003ffeffffbbffffffc001000044f04c603c0c1780b0f26c62bc9c3f93b1fff0403ffff90a20ce2c2eb38a4ef59b0d939d7c9d3f93f5
  | 0, 2 => 0xfdd0403ffff10a200d939d4001000044ffffffffffffffff0000003ffeffffbbf04ff03c0c1780f0ffffffc00f5800fff04ff003f2e87f4bf040403ffcb10a20
  | 0, 3 => 0xffffffc363c06c4e0d939d4001000044f04ff03ffcb7fff00d939d4361806c44fffffffc0d1780f4f26c628362c06c0a000fbfc00006f5df0193914001000044
  | 0, 4 => 0xf04ff0000000004000000003f2e87f0bfddffd7ffff7fffe0d939d43f3e87f4f02239280000800410d900d4363c06c0e0223928090281341f26ff2bc9c3f93f1
  | 0, 5 => 0xfb0000006f5dbfff04ffffff90a2f000fb0000006f5d0f26c62bc0c1780b0fff0403ffdb10a20fddffd7c0d1780f4fddffd7f6fd7ecfeffffffc001000044
  | 0, 6 => 0xfffffffc9d3f93f50000003ff0a7ff9bf26ff2bc0c1780f0f04c603c0c1780b00000003ffcb7ffb00fb00fc00348000ff26c62bc9c3793b0f040403ffef90a20
  | 0, 7 => 0xfff042bffff90a210000003ff0a16e000d939d7ff1a7ff440000003ff0a10a00f043d03c0c110060fff3dd4001000044f043d03c0c1780600000003c9c3f93b1
  | 0, 8 => 0xfff0403ffff90a200d93900363c008400000003ffef7ffba0000003ff0a7ff91f26c62bc9c3f82b0fffffffc0d1780f4f26c6280000000000003900360806c40
  | 0, 9 => 0xfb00d43f3e86e0e0000003ff2e7ff0af26c62bffeffffbb0d939d4001000044f04ff00000000040f04ff2bc0c1780f10000003ff0a78a00ffffffc00d1800f5
  | 0, 10 => 0x3ffcb7ffb00fbc2fc3f3eeff9f000fbd400006f5defffffffffdb7fff4f04ff03c0c110060ffffffc00348004fffffffc00f5800640220028090281301
  | 0, 11 => 0x3ff0a7ff0bfff04ffffff90a24ffffffc00f58006ece2c2eb38a4ef59bf26c62bffeffffbb0fb00d43f3e87f0efddffd7c0d1780f4f04ff2bc0c1791f1
  | 0, 12 => 0xf26c62bffeffffbb0d939d7ff3e7ff4e0d939d7fffffffff0000000362c06c0a0d939d4363c86c4f0d939d4363c00844f04ff03ffefffffb0000003c0c1780b0
  | 0, 13 => 0xffffffc0010000d5ffffffc00f5800f4f04ff03c0c1791f1000fbfc00006f5d4ffffffc0010800450000003ffeffffbbf04c603c9c3793b00fb00fc3f3e86e0e
  | 0, 14 => 0x3ffeffff2a0000003ff0a7ff000000003c0c1780b00d939d4363c07d4ffff0403ffff90a2bfddffd7ffdb7fff4f04ff00360806c400220028000080001
  | 0, 15 => 0x3ff2e7ff0affffffff6fd7ecfefffffffffff90a64f26c62800c1800b1f04ff03c9c3f93f10000003ffef96e2af26ff28000000040fddffd4363c06c4e
  | 1, 0 => 0xfff3dd7ffff96e6efffffffffff96e6efff3d03ffff96e600d939d7c01078044ffffffffffffff6400000fc00000750f0d939d7ff3e10a44fffffffff1a7ff44
  | 1, 1 => 0xd900d7ff3e7ff0efffff03fffff8af0fff0403fffffffbbfffffffff3e7ff4e000000000006f59b0fb00fc001000004ffffffffffff8af4fff0403fffffff20
  | 1, 2 => 0xfff0403ffff97f2bfffff03ffffffff0ffffffffffffff6ef26c62bffcbfffb1fff3dd7fffffff64000000000000009bfffc62bffff90ab1fff3d03ffff90a60
  | 1, 3 => 0xfffffffffffffff40d939d4363c00844fddffd4001000044f040403c0c1780b0fffffd4363c06c4e0000000362c06c0afffffd7fffffeefefff3dd7fffffff6e
  | 1, 4 => 0xfffffffffff7fffe0003903c0c1780f00d939d7ff1a7ff44fff3dd7ffff90a640000000090281301fffc62bffff90a20fff3dd7c0d110064fffc628001000000
  | 1, 5 => 0xf26c603c9c3f82b00003903ff0a7ff400003903c00078040fff0403ffff96e2a000000000248000bfff0403fffff8ab0fffc6fc00f5800bffffffd7ffff96e6e
  | 1, 6 => 0xffffffc363c06c4ef26c628000000000fffc603fffff8ab00000000000069191fff04d7ffff96e2ef04ff03c0c110060fff3dd7ffff90a64fff3dd4001000044
  | 1, 7 => 0xfb39fc363c86c4ffffff03ffff90a60fffff03ffff90a60000000000e5800bbf04ff03ff0a7ff400d939d4363c6fddf0d900d43f3e07f0e0fb00fc363c06c0e
  | 1, 8 => 0xc228000000091fff3d03fffffff600000003ffeff8ab0f26c62bff0a7ff00f04ff03c0c17f5fb0fb00fc3f3e80a04000c228000069191f04ff03f6ed7ecfa
  | 1, 9 => 0xd90000363c06c0afffffffff1a7ff44fddffd7ff3e7ff4e0fb39fc363c06c4e00000fc00000000f0d93903ff3e7ff40fff3dd7ffff90a640d939d7f6fd7ecfe
  | 1, 10 => 0x750bffffffc361806c44ffffffffffffeefe0d939d7ff3e7ff44fffc62bfffff9bb10000003ff2efff0bf04c603ffcb7ffb0ffffffc363c00844
  | 1, 11 => 0xc1800b10003900362c06c4afffffd7c0d1780f4f26ff2bc0c1f80f1000c22bff0a7ff910fb00fc3f1a07f04f26c62bc9c390220fffffffffff90a64
  | 1, 12 => 0xd939d4361806c44ffffffc00348004ffffffd7ffff90a64fff3dd7ffff96e64f043d03ffcb16e60fddffd4363c06c4efffff03fffffff60fffffd7ffffffffe
  | 1, 13 => 0xfff0403fffff9bb1f04ff03ffcb10a600000003ffcbfffb100000000000000000fb00ffff1a7ff04fffffd7fffff8af40000028000001101f26c62bc90279300
  | 1, 14 => 0x3f6ed7ecbafffff00001000040ffffffc0010691d5000c22800006f59b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 244 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 244 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 244 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 244 then wireAt i else 0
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
  | 4 => 1
  | 5 => 41
  | 6 => 622
  | 7 => 2438
  | 8 => 746
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x359edc7e
  | 5, 0 => 0xf8cecf85ec750e65e7fbcc8be79dfa60e776916be2a5be22d9a29a35d594dbe8c8fe126ec7c99dbec302e146b4995dbca798be069efa9b9b9e3c8bf697c490b8937d81e29334095484dbe1d1821468217616617371a1bea070a1a5536f2bb93a54b10d0b4edd04774a361d10478557ca3faa4a8a3cb4475331d52f332dad191c2d89ac8326f9816220ccbd971a077bf217fcf08516a422cb08dbe5d306f786ca02e354b5
  | 6, 0 => 0x1c4478291c23e8ea1bd96c7a1ae554351aa153821a47aa121a3d0b5f1a2c019b1a05281618e35781185ae16017e94dea177c24c6173f9e601629c7e81603466915e6266714c27d321324e9aa123ece331125c5fe10e6c21710a3b7880ffbfffe0feca8e60fe5c9560f6bbadb0f39231c0f256f9e0efd143c0e9214770e4057e60e2146200d71e3160d5b758b0d397a6a0cdf040e0bc24eb10b917ea70aced2490ab1918c0a33c9650a313aba0a0d2c480a08234d09fa4f0909cf589908d7f62e073c0d4906d3a76b053f3f98051d648403df1df803ddfe97038dfa1302ffd07002da3d91029b3eb601ea019001c3bc7d0105986200e9259300598859002ce968
  | 6, 1 => 0x379a7acf37951a8f36d5c05a36d19d76362447b535b1ab28351c8c7934bd92e334ab51283445ac7833a83f663395cf303390e857336650fc32fc7e7c3277168d3267de9931ad60fd31356484310afcac30d10f432f8f828e2ee5b6912ece18e22ea97e682daaeabe2d7859662d08b8132ca7cc942be8ef8a2b9e44a72b5925ee2b4fd7bb2ad82ba32ab3b9702a667d00288899a12884ead1274a21c42682b8ec25fa3fed25e96bd024fc96af2470566623e56af6239ac0132384ea852356c7972334fb0f232910e522b07895227c8dde2230caa422085e9121bedcc121aa0476219bbe5020d921aa20af90d71fde28751fbbaa661eb46e121e06cafd1d19e9a1
  | 6, 2 => 0x5511616d5461d2e454418b1c53cd33015306af2e530110b752cdc40e5190c5d65164ba3750c31e4750adff08508cbf0e4faa861b4f03b70f4ebf1ea34e838fd64e4c7e254e3b60b84e382fb24e1594024de309c84dc98a5c4d5361564ca413f14c2df3f54b7ddc064b688295494fc6964938518648893a7a48766c3848758c6048634aaa47f0c1ec47a7018746bfb55f443e78e94318995041d93827418c357a417ae7e740c8f13b40903154405380cd3f6614333f292af43ea34f7a3d893d523d6e69073d6089e83d2989a73ce2c1c13cc117773c545daa3be09d3f3b73fcfe3a9af2043a6ab26f39fd831239d3fd5f38aa9742384a469a37b8872837aeca81
  | 6, 3 => 0x6ff442ca6fd531076f2dc9df6ebc28e76ea49a806e6707666dce3ec56d7530a76ccdd6fd6c29f91e6bafd0386b8293ac6ab51afe6a44610469fdfe6a69ee8ee269904ec96859eedb6800f41367f297e167bb5db4676894d766427f576522e84b651986d864a0abcb6466010e6452eb0d63e8e7d063e85849638d5a01636a5273633801c262515619620428b56167f14560c081b76082bd346059dc2c5ffd6f7f5fc500f95f8dc4f65f645f245f3c4d2a5dd275755d013caf5cf85b635cd1fa5f5cbd2cd95b43f8ba5af05dc159fa5b2859af9b0258e8728358bcfd2358a02deb5890b81557f8662e57c6b2895738c8965737fc8656339292556b24e95534cec4
  | 6, 4 => 0x89f5a01189ea70d589c28f9388f3d6cd88cde93f8825b57d881c3b6d876762fc86eeafff85f0e41684fccbd184e7433584d98572849fcae68485fe988443793783a276fb833bb76a8305193681d932c1808661d77f63de687e6691177d8db0117d53dfa17d36b62f7ccb5a977c19adc17be36d2d7b3832d67ab6d2f37aad135f7a98c0657a5afbe279e2b90a7937274678c7d28f78b9448078b1fbae77895ab27774eceb7716bb717706196e76c4582a76c16721764d3db575d79cd074e917c374e88858747f0ed774391d8f73d9f90173706ce4736c3eab72ef6dca72ba933f71f2137670c44dfb705d736f703bd3727024730b701d61637012322770080e0e
  | 6, 5 => 0xa3593c72a2c7ab40a2c78c72a2825c71a1cffec4a11d0016a11bc242a0ed37f6a045d3e79f62f4729ebf81e39eb63d339e31851a9e2dbe589e08aa719dc857899d13f6189cdd57e49cc92ced9c9d873e9c72a3fe9c23eb979b05ece899b4468896f1d7c796c4db05969a8ba79608e46d95ab193295805ebf9562efe7950fa574946f1f6a9442585893f7343d93a4b7de926671a691ca75ba90b220929095b3749070b4e690672e7e9000e36c8f92be688f33932d8ee74fdd8eda850f8e8a99d18e7837368e1f57f18e0d070e8e04890f8d53106a8d5005f68caed9398c9df0698c9621f18c5cd5bb8c1fd62d8bb335ec8b6352d28abef05a8aaa32eb8a19a66b
  | 6, 6 => 0xbba463c7bb95a876bb8e3b68b9d2e626b9adeee5b9968a82b97fc8ffb9653685b8feb566b8b29ae0b8572c2fb7d49e3eb7d4727fb78692ceb71a3c49b71a1d14b6f22194b6e6a108b6c8444fb5d89775b52aef44b50a0c46b4de2b96b40a363cb3e2895cb3965d01b385203fb3027205b2f17051b20c714eb0f812d0b0a8cc00b04c36d4b03ca86db02b03d9aecbdfe5ae146348ade9db15adcf72ebadc22a23ada75d31ad9b7be8ad73aa6eac41a57eac3eb054ac251fbdab8bfbb6aa79f4fcaa592b35a98398f3a94d8750a8fc3611a847fa02a7988c73a705aa9da63ed9daa63adfd7a563ffd6a5363430a4e0dc78a4a10bd2a47d430ba409ce84a3d33496
  | 6, 7 => 0xd0c05e29d0ad432ccf79b7b0cf29c589ce978d00ce931fa6ce6a62a9ce5f333fcde62272cdaeeba2cd9382a8cd830333cd2b9bcecd0e4f52ccf1501eccdab0b3ccd97be5cc22a61bcc1b0ff5cc10aa7ecbc5a530cbb893b3cad7f953cab7206bca345165ca14e71bc943a257c88f046ac87cad4bc7c04ba4c672cac1c660c4d6c6552c83c5fd5e6bc52120bcc51c6a56c48b5772c411d2c4c3a5fa49c3415850c2d474bfc2a0d246c1f2a3d0c1397415c125c4ecc112fbf7c0b62306c0a5a8e1c0920075c05ea913c01b919bbf83e119bf641216bee64306beb73b7dbe794a80bdf559b3bdadc90bbce75020bc9fcb20bc9d66d3bc6b4150bbf07120bbc1cc9a
  | 6, 8 => 0xea2c2a3fe86b5e54e7d81f29e7772d12e725f326e6527f1ce64c55b1e54ede62e4ae5858e3fad28ee3f0eb6ee3d70c28e3ae0841e365a37be357f838e3556a85e33be9bae323f28de31d7194e2a22ed1e28b1954e228a5abe1f754dde11d910ae0a44614dfa049f4df5aae1bdf131d73def4a904deddbc76de4ca488de167681de0d214adcb9649cdc160beadbe06c38db383a8edb19ed00dac55430da814efcd9a47bd8d96fb1f8d88beba2d836fecbd80c3356d6437ffed5be4c9ed4a83640d41e9489d3bd32c5d371c5b6d316ce88d2ccfe47d2595127d2555ac5d2186bafd1eae7f6d1d50bcad1c0e224d19c6ca2d1934c55d18e0737d1793065d13e63ff
  | 6, 9 => 0xfff239c3ffaeeb31fe0eabd9fd45c0a0fd142868fce197defcc34916fc7a3de2fc42960afc1db866fb964055fb301086faeb22b7faad2b10f9a8b337f8e255aaf7560a7bf683f982f6807c71f60d8aa8f5d8855ef524d58ef5013144f4c47380f3503c5ef326368cf2129794f2073a97f0f66ff4f0d8e625f0733ccaeefebad1eedb998beea60df7ee8074eeedf5f615edec1ea2ed92f178ed77faeded2150faed1c7ab3ed06c1c9ecb12c2eec4582deeb0cdd32ea8a96ee
  | 7, 0 => 0x6dc1cba06d133fa06b4747606a471e50694c2350674bcee065b88aa0620bd3c0612365d05f6b71805e72f7305d78d0e05b8ad5a05b2eac505ab6a770573298d056af0ba0567fa510560aa72055be94d0544cdf604fa6d9d04d064d1047e8d150473467904715e16046f3483042978390408fbf90405c08203ef618d03e863b503e0152903dc30aa03bbfa0b03afd08103ad58cf03a7a7ad03887dd8035dd96e0342ee7a0335143e02fbbdeb02e42d5302db817802d3625402aba4e80265ec620263fddc02463e470229321f02210919020343d901e806dd01e7700301b19fba019f51af012d94cb0122554d00e52d7e00c5072300252651001c45a1001528ba
  | 7, 1 => 0xcbb9b490cb2e1170c9328990c7515ce0c5be1980c4d96010c3025590c2d1daa0c1de1fe0c1b94cd0c11c00d0c0fe2340be15d200bb355150baeb4de0b5d6d290b56d81a0b50bf8d0b236e970accf95f0a9cd3050a5db90d0a51d1c70a49c2db0a3643350a2d502d0a2632930a1c88f40a17f4570a01adfb09c8d28f09baeccb09acb38409980d660993718c097e4be1097a53e0095537f9093db6800931d2630904fa14090422d808d775d308cb9ce108c88bb7089aa0f8088ec9d50883b66b087d4564086df8bb086ada430844e06f082b9e3d08028ac807e60fd707e435f007cb813407c5c71107a1618d07983db60750f592074e4c28074e33b2071ebcc6
  | 7, 2 => 0x133bd6551332ca01131b184412e4a74a1255565b1238304e1231c29f1229b72711c9fc591194d57e1158bc8d1149f22211319c93112565b210f945ef10f5763010f31c5810c3b4c6108dfb00108d2ef010873aff107e292e1056c74b101cf3100ffd599a0feca8e60fe584bb0fd8b3870fcf05c80fb89c5c0fb5a8b10fb172a50f9f8c4e0f8f22d10f66eb650f5896ee0f52f7e70f4449ac0f39231c0f250b2c0f232de10ee9a55c0ee047db0ed51c0e0ed4fd100e68f5ce0e61175a0e5a0b6a0e5684bd0e41de8b0e1170b10e0b84730dfa82c30de050250db9ad4e0daeef0b0d6a41550d20e65f0d1a20270d152e4a0d0a77ec0cfdf2310cdf7d160cd3e965
  | 7, 3 => 0x19763e0f19729319196926bf1968ee0f195708111938a66f191c880718f4153718baa09918917f94186b8f5c185ae1601840553e182077a4181b10ba17e67a9117e17fa417dd0a3d17d58bc317cbc60d17bc20f017b9ecc71783d36c176a6ff91769b9701747ce4016fc749216f1fadc16ddbd6216b5a5a316b0e23816a13f01169ad4dc1682538b1656f99b1635ced615c5698315b8d2ee159e41e5159c89ed159b4cde158342ca156d65df155cc95715554fd015522f70154ef37815303b881515e261150dfc8014e6f9fa14b70344149a4ea1146907d9144ddb3d1410a821140c94de1405c61e13fda56313b49226139e8f96138eec7e138bc72e1345c7c5
  | 7, 4 => 0x20a9991b20a37ff720a269f0208cb324206d00e3204cfb9c2011cf641ff874121fd910571fcf4aa11fcef5c61fc1b3651facd7a31fa9b9161f90ec081ed593121ec8cee61ec8b1a91ea89fbe1e85d81f1e82e74f1e56cbc31e282b9f1e2098c81e1b2e8b1e0058df1df5c4f81dca328c1da3b7e81d7fe65b1d2710f51d0c61251cf266f11cbc6c011ca711891c92106b1c90119b1c6ef0421c54452b1c1695531c166f5f1c0377111c02e4e51bff47e41bf4b44a1bb5a1481b9b06e31b8f4bc21b77905d1b67bfdb1b23c71b1b0cee2b1af7262a1adb9ef91ac66f081ac426e21a939d131a76b50e1a28899f1a01f53119ed676819dee4d419ba77fe19b45c24
  | 7, 5 => 0x283877c8282ec36b282e0aca281da14c2807443f27fa169d27de3d8227d6d48b27c003a927bc39d027a4a8492794709c27872db92726dd4727183f2d26e2372a26bb68d4269d048526941af326716826262615ab26144d362613f6fd25eb7b9e25c5d19325bbaabe259918d025836aef2579079a25613c152543845225029ba324fe889724c4815c24bff09524b28a942461748c242a74e023efb98523e95a4623c9233623aa13392389cf182371f15e2363757d233bab0922b0f35f22804cc522670883224a0743222383cc221bd38f21da66e821677a51214d3e85212934402118d8ca21125065210940e42102b3f420fb4f1320dc7ec920cb0c8a20b6d828
  | 7, 6 => 0x2ea3657f2e65c3952e28a2bd2e1f778a2e1d68462e1add622e19d2062dd5e4112dba570b2d96a3282d9502332d80e9352d40691b2d1a98902d1928f62d189d522d0b08af2cc6b4a22ca651be2ca5acfa2c9c92ba2c93efd32c8637172c13df762c0d41422bc312f32bac5f352b6d142c2b351a482b32ee6b2aff1c0f2afbe5a92ae40dc42ada82fe2ada61fc2ac5b9242abf74ef2aa950482a7f6c962a71ab6e2a5f79ad2a335b0a2a20277c29fa197129ecb9ad29ebfa5729e31ab929d34d23297400f829676491295f0df3293c0fd5293af7802930d59c292cb8d4290449ee28e07b2128c3a7c3289b69732885da4d2884112e28788e18287085772841347c
  | 7, 7 => 0x35265444350939373502d30834ea9d8534d1c21a34c730bd34b3dda734aeaf2434ae4d7b34a12abd3465f32b3457b942343baa9e341c5d50340c055d33f8b6f933df7b7b33b8069c33addc96338c9ad233725b2e337098c033036e7132dfb21b32d4864e32c2068732ac8e8132887c6f321b134a31f3ad7631f34f6831eb022d31bdaf9d318e383a31345a30311656bb3107d3ae30fab30230f9ec0330da716d30d3ff1530c9794130c2219f30b123c530a99e1430a1ae20309c69a1308f3f3f30888249307c57413074800e306461c73044b910303a5178303247ff302f8f992fa732f32f775b232f45a48d2f244e602ef590472eee210f2ed7b56f2ecf95bd
  | 7, 8 => 0x3b7bc3343b5254473b27d3a13b1fa0fa3b1437703b02a7df3af81cdc3aefec363adb92773ada7dae3aca73853ac456db3ac40a993aa0418d3a9deb413a9cdd1a3a936fb93a8e31643a8927f03a6372fa3a46f6ad39f6d3fc39f5ae2a39a5a9a639a4d20d39956045395f96ae393fefff38f267cf38e99df938c12eb938ad22a83899b8e13893beba387cf532385f36ed381d549c3805db1037f131a537c08b40379b233e378a8f7f37808de03729f2733709d18b36f1a5a336c0b59336817d7636727dff3655c513362670f83622fc1e3620a030360686e435e7bfcb35db239335d968a535ccf2f835b6dd36358f846f35895b04354c0f9d353ffe8935389f97
  | 7, 9 => 0x4266f78e424d2f5b423f8f0e41eec1fc41e0677f41d3439141d2554b417ae7e7417604ab4171117d41588a44410ec54a40fdf0b840fd5c8940fbfef940ba3bb340b7d67f40a1669c40587af63fc6f07c3f9fabee3f96f1e83f8948a83f633f803f4ff09c3f25e83c3efae0763ee60e733e964f9a3e6756903e51fe3b3e4cdb073e2a98cc3e294fff3e24e9a83e2424c43e1b912a3e19f81b3e1439d73e0301fa3de6cc3b3dccbcab3d7b3eea3d71fd593d6b71c53d4d12c53d249fa53d1bf2473d084ce73ce410fd3ccff6cb3cb7623b3ca51e343c7eb0e93c6977bf3c5cd0913c2865463c1fe1e43c05e1c63bfbc27a3bed95723bc01a9d3bbb8b303ba45360
  | 7, 10 => 0x4860daab4852601f483be7674833548e4831b49d4816b57647ef23c547cd22e347c0936847b9f59247989971478ccd3c478a6e5d47623978473de1b24730886946eb3efc46d9577146cfadf846a5aa934646e00c463f6b2245f4fb8345e42abb45e12de845b5059c45a4de7d45a4980845927097458c1b08457ce1024566e491451526ee450d58f644b0b53e447f5f9c4477af8f446609b6445383ff4448bf43443331984421a80f441fad5c43ff470e43f9671443f9082943f8662a43cb05f943c11da543bdd24743a4a4f943a00a7f437f917b4357527d43546aa643512912434d0023433fa33f42e4c5bc42ad945642a809fe427e2d324277a4cd426dd934
  | 7, 11 => 0x4f1c75a54f0a1a614f09552f4ee60e444ee201a54ed591294ebdb7684e83672f4e3c11704e31041e4e2ff7f04e19c9cd4df9f4364d7c1ea04d7295aa4d121f5c4d10dd8a4d0e53624cfebf194cd3f7294cc3be474cb7f0c94cacc4fc4ca9aba14ca53e9f4c8b8f134c7de44c4c74d9df4c36b62c4c2e2dab4bea604e4bb6a0f34bafb81c4b9779ef4b5a26174b550f714b0721694afcfe734afc9a304aee95694ae809a44aac3dc34a7fa04d4a699e564a6005a64a4cd7ba4a1b18154a07ce474a058ddf4a04bd4649d5d9df49b03c2b499f41ff498aeb904948608649313e4e492a2f2d492558114909972048fdf2d748cf479448a0c9da489e7dbe486b9cc5
  | 7, 12 => 0x54c74ec254bb755d54b2151054920a80547d82545478803b54617bf954566bc6545424d35431b23f542a9fec540efd8e53f8e5f453dc75bd53d8dd9253c3f8a453bbb74d5395b0f55385f47e537f76e6535d66b753561912533d603a532862f052fe543752f4cbec52f219fd52bf5a8352b2351452afc25752996d67528577355271f78f5270ec6c526f455b5260076a52368d01522087b8520551e451fb152a51db4f1a51d54e515194e401515565325148472e513f899f5104401150f73d0950c1a5e050820d1d5073a025506f731950429db5503e3f225013ea8550039fe04ffb3acc4fe0d6344fcde3704fbcef414fb750c94f968dac4f961a4d4f85907a
  | 7, 13 => 0x5aedf30a5aed0b785aca5d735a9cf1fb5a910ab55a79a54a5a757c235a7232805a69bac65a656b815a55be6c5a06035559e37c0159e2499a59d8d2e559cb464e599470e7595870de5916f36a59166efa58c2ef5958612ef15842b2e65813abce580cf400580aba2258039e4a57b5072c578258d0574a3c0757378c3857213a1457106ce8570607de56fb2fd856f51c3656cabbf056ac910056abf8c156a3343e569e151f5697767c5693bce856713ef9565a3d7756590b95564ff1ed5618d38c55f8209255eaa36555e7a0d655d9162255af346c5593c9de55784b9c557334945571767a557159c5556da6c75539a68b550f9dbf55073dee550243ad54d46c45
  | 7, 14 => 0x62d8cb5d62b7af9162adb27b62796e4d62626a1b6205d88361f7222a61c7627361bfce0460e5b79460d3573560acc2c760a3fb55608f01096061a65e605c2bfe603fd012603482b5602ebcf1602bde88601d50b96013f4555ff7d54a5fef18d95fe54eea5fcd3a315faa2c4f5f8fed345f83829a5f798e3f5f66e6445f4c913f5f3975ba5f13a1b05f0fe0325f00935f5ee0e9d25ed1d7c75eb355125e2b0c335e1f89135e0ae56f5e0044cb5da62f275d995c535d2b433d5d1815015d068fe35cff8ca15cf0a9455cb2738c5c8704475c8048ac5c7c04cf5c46243c5bef74535be7e2d45bdb091e5b60eb4b5b5bf8525b5840ee5b3254e55b1760205b10def8
  | 7, 15 => 0x69d06f0569cae70769be6e3d6991695b69904ec9698f8f776986998d69658b746954d60169548d246954782d693e0e7b69368570692befcd68ff83c268ddca6368c78de068c3f13e689eda766821e50d6821124f6814c4b1680afefb67f8c41b67e36ec267d0bec567c3a34567bd3c8767adb0e3679b211f67947240677efbbb67796d5c6776708767729a9d676e54196742a7d36722c01367059b8f66e46e6666c18c7966c0728d668c7880667cc29c667a7b56667312616653a3d96640f86d65f1537665e93dc065dd7ad365819eda655258d664b7656c64a6aa8e640cd66f63d1e19963b72ebb639d7a816376351f63629167633cbe4b632afeaa62e9c1c9
  | 7, 16 => 0x70cbec1270ac39d17096dd277084376f707653cd704a65906fef05cc6fd024f66fc727d96fc2e2136fb2fb396f658ee36f508a4a6efc04706edf7c9c6edb83966eb17b956eac48236e9604b16e7696f56e6dbd796e2912af6e09f0ed6dda2e476dbdca856da336b66da035b16d96b3616d72199c6d652fc36d567dbe6d1b550a6cfbca986cfba4ef6cc879026cb455396c6b07056c4d15d86c4a4ff06c3d6c836c2278c76c0ecbaf6bee9c076bcc8d236bb6c94b6bb38dc86bad69396ba0ff156b9d21576b9ca6a46b6d22af6b504f2a6afb3f026ad963c86ac5e7666ac4e77d6aa9d6126a981a826a715e8c6a6c21046a6192b66a3a5f1d6a2d755669fdfe6a
  | 7, 17 => 0x77a8faba773a9c7c77300fd3770282c076fe0e0e76efe9c576e3013076d0023276bbf7e376af784d76a6eed276883f0f76819728765f42f576554d0276539f5e761777c47607a4ff76010ff075f001ec755e16317537454074dd2a1a7480d24774730a657463a89f745b7d897440f117743129e87412504373f750a373b7125c73b11193739d6ef27394462073722950735d6ad272bc21e472b04c0372a64171729b2e077293407a7233e9a8722f623071fe46de71fe05ed71ece1b871ebea7c71cfa26f71cee00e71afb552717d774a71686d2e715adeae713d5d897124adf07114f9d6711403f870fbe21470f3945670e8ab9670db175f70d1106770cd5ae4
  | 7, 18 => 0x7d64f10a7d4a419d7d40fb817d3d964e7d22d1117d0c8cbb7cf70da37ce0aeae7cb55eb97c9fbb307c85f1297c42909f7c34d6c77c2e85b57c1ebfe47bd9c1ce7bd8a2127bd6da417bcf9d887bac4d1a7b594b057b3657e27b309ab67acca4a27ac3e1087a9eb29b7a7c47d27a5ac6337a5716df7a45e6c37a451b0379ef6f1079d94eb879d5350479c81d3079c53e6079bcff0679700e8a7968f2b2796200be795af538795752d27955f1c47941415e793ef93078ebe05e78e7ad3878de9bf378d8d13c78ba6f2e789e7b0c788c2ff578823c8a7881ab04786dfc597862d6897860e639785ddb127806e96477dfd53c77dbe41c77dbdffd77cbd18277c666a7
  | 7, 19 => 0x844f1631841cbaf984135e9583facee083f73f8a83e4530483cbd3c083bf71ac83b377ea83b31a7d8369a809836650848363c3f68341e6cc833c7e94832cb6db8315c7328302b3d682f798d582e87a7982771924820ee7898200dc47819c32b2819b4b0881975c2381957b3581704eb8816d22cc81573a69814aa3528147aab08128f3f380e8d70280e3c6c680e20b5980de33ee80d3e75480c5100980b18522805199b480458e7c7f84dd7b7f8349fe7f5b88137f4a638f7f34c9357f2ae24b7f295a5c7f2619507f1dbf9e7f0c43de7f0b838f7eeda02d7ec9c7b37eb20dc27e9e811e7e5eb0787e151cff7dec58af7de629e77dc7732a7daf3cfa7d6b8e99
  | 7, 20 => 0x8abc62618ab9e18c8aaa1a038aa94f158aa2abe88a7a9db88a3b11f38a22a43e8a1656d289dea0d689dd480289dcda8889bf68078998ffc9896dabdf8952d79489463607893198eb88d4431e88c3bb4f88b703e68888147b888486d18869664f8856635b8820d24187f2185f87e29fff87d866c98778745f87693cd5875e584e874f8de9874a584a873c288b8738119c87299de48726336286cd349d8669e687865fd91e864345b3862eae4f861a5c81860c2be6860bfef685f6bca685cf5b4385a7cc8385a4cbd185940efa857f37778577d8858574e5528562cae28521cc8f84f3169584cdc56e84c8f40284ac2d0784a52c198488c06e845b963e8453f5e7
  | 7, 21 => 0x90ccfe8890afc033909436919063d3a4900e35ef8fe691558fdbeb5d8fc881968fbfa2c28facd3798f8b65ae8f4ddcde8f2f8aec8f215ec08f088a868ed8dd848ed6728c8ec7b0ec8ec451bd8ec351418eb6e2ca8eaf7f208ead3fb68e902fad8e6b60fe8e5c4e468e59b60b8e5910f58e3d634f8dff31bb8dd05b6d8da850658d9ebf6c8d9ceb668d8425078d7aed198d7869e68d28b2708cefa32f8ce0caf98cd297818ccad26d8c82d77a8c4f1d258c3afb688c2f1b5c8c2b3bce8c095adc8bf682a68bd8ba188bd6858c8bb2b8e58b6a2f168b69ff958b67488a8b6352d28b55b5f88b414eb68b33f1af8b303b6f8b2d69678b0551fa8ae474e18addff2e
  | 7, 22 => 0x97d96b0b97d1cea797c4975d97aa230d97941ecf9781008d9773f442975793bd974a5a399728c2da9724c77e96cbd80a96ae3f2d969c89219667cfd8965d3a9f965c9589962b57129619386495feb81b95e626af95dd264195d6492b95cc8b04957a4427957a19a99556de6895546bd0954d6df6954c91e4950f3526949a1183947cc7b29466b5f394603ffe9437159c9421764c941f45fe93e29c4493d56e6b93593a8c9340ec709323bdfe92fb6e8992f9ae4292ddd8069296efa992646ea3923924e7923619c092352ad9922628d292118e39920b519791ecb7d991e1923691cac90e91b813ea91b41eab9180cfe5917d6985917a50eb9143acf291109a51
  | 7, 23 => 0x9e0665df9e05ebda9dfc23f69df4f9a79debb0569deb9d439dcf7e389d8e14769d6869949d3f16bb9d3e8f329d14bd429d12b9ba9cf729b79cee05e09cebfdea9ce83a339ce503cd9cd5fbe69ca61f269c6d66999c3461a49c31e4e49c0a3ca09c0945a09c0635639c029e899bab3b2b9b7787f89b5bb1f19b53791e9b2dce579b2a611f9b1514779b0e75849b0132a19aeb76b19abae1599ab8455a9a9d4eb79a8bf7aa9a67f3379a4707359a1dcd2a9a1dc3629a05b94e99f1845d99c82af199b7a33f999e2244999ca1e9998dc66d995d02aa99542108995097ba9937be1a993636ee990ffb6b98f5fe4c98a6ec6898a206619836ef269811ba8397fd6b5a
  | 7, 24 => 0xa4d35194a4c25faea4b7b929a451de7ea44dcee1a42ac53aa4234630a406231da3a86329a3a12717a39c9fa5a375a935a35de210a3569a00a33be304a32d150fa304b735a2b50c6da2729726a26fa34ca26ac316a24ca910a2428056a241a4fda23d3a6aa22151bea214873fa2066a62a1f4e361a1e53f60a1bcf586a1939d90a16ff5d6a14a8c27a13530fba1146739a10bf6fba101dc92a0a58af5a0855b69a06bbb55a03a73baa02f2af2a028cb9ca010042b9fc06a3d9fb1a18e9fa3366c9f7f2c7f9f1dec7a9f18498f9eb1c3c19eab00239e846bb59e7937709e7922d89e6f30de9e59eb029e56811f9e3bb3879e36b0469e33d4ec9e2dbe589e0d47ce
  | 7, 25 => 0xac0970d1abf9e0bdabe1faf9aba7945fab7bab3aab377bdcab24bc6faaf36980aab8de38aaa6fe6faa82d705aa61b361aa4ba25eaa452991a9bbb7c3a98ae791a9851227a9801ee4a9744f92a96f6c7fa947f467a930a090a927f774a917ebcda8d0e661a8cd2faea8c3acb6a89c906ba84315e6a82ed5cca8255610a7df1306a7c8dcf2a7bcea0ea7ba6418a7a89a1ba79f1c77a79c234da78974f5a76cd643a75d1072a7352dc1a73369e3a7070867a6ae84b7a699bdbfa697cd48a697208ba6964205a6768364a6375980a600dd48a5ef34eaa5ef21d7a5dc1862a5d302cca5c927e6a596fabaa56961e6a5438ba2a54213c6a51841d6a4f374cfa4f18a74
  | 7, 26 => 0xb2a359d7b28f99edb28cc84eb27d87b3b26acb3eb23ccd8fb2069b61b203ae37b1e9f931b1a60c98b18896bbb1838f47b177d426b165918ab14b4412b0bd8805b094df54b08e6291b086c2b3b0772feeb05b9922b0458977b044ba39b0443e12b03b1c5fb01c3732b00c731fafec201eafe9653dafd5efccafbe655dafb5dacfaf9eea97af957413af88ed45af81c9c5af7e5c2daf470c66af44fbf8af2022c0aee9412baec114e0aeb8f7e5aeacd1bbae7c8ff5ae7a07f8ae732135ae448bcfae37ebe9ae08364caddc392fadd89541adcd7a96ad9e7681ad5c62cbad4fb26fad13ee5aad09eef0acebc603acd6670dacbf819aacb391a9ac8550d0ac203c81
  | 7, 27 => 0xbaecd58bbae435a9bae2b179ba6ddb7aba5539c2ba3a7919ba2fc850b9f8020cb9e4e00cb9dd9279b9cec865b9ca7d3ab9c6ad7bb9a8cac8b9a82248b985498cb96455b7b93a9098b9125b9ab8b4c543b8997bc3b82ebfcdb8110090b80431b8b7f96484b7c1e9f1b78692ceb73008afb72bfc32b6f1867ab6e2d1dcb6df6e11b6cf96beb6b24b4fb6837379b675ad37b66db2f5b645a547b6358400b6187b80b60754e6b5e1844eb5df9bc7b5ba85f3b5b77e2ab58c339ab554a760b533f09fb52bb7ccb4b63368b46b6fb3b41f3c63b40748eeb3e3cae7b3c9c30bb3aebd22b3686ebfb35f22cfb35a2bf3b3562109b3520c41b345a3a5b320141eb2e61f3d
  | 7, 28 => 0xc0c3705dc0b58cbbc0ae4188c0aa5d7fc0a7fd53c08bbe84c088584ac08340e2c062bd7dc0324461c02871dec0178e5dbfeb3779bfe5d187bfc70d9dbfc580dcbfbbd587bfb3622ebfb0bb14bf8fc338bf8928b0bf61785ebf52f044bf325658bf1361a9beeea0dbbeee72e6bed1f422bea46b23be4929dbbe3b504ebe302c54be196fedbe159bfbbe00dfbdbdfcbc5bbd8d30adbd16353ebcf98975bcdb163abca06b93bc9e9b85bc885194bc7ca571bc4e049dbc1d99c2bc1d1430bbfcd59abbf2c6b6bbf07120bbecc5edbbe6e79bbbdea910bbcd479fbbc7133abbb4f983bbac5b9dbb9f5d81bb7be6e9bb6bf353bb49c479bb47bb4abb3f33fabb151e4f
  | 7, 29 => 0xc79e44c6c77496fac770db74c75c52b8c758fffbc742e426c740ca57c72a8082c722d832c708d5a6c7049024c6d9a3e1c69e7be3c677c7a3c6303997c62acd25c62abf24c5dbc5b7c5d82793c5ca4838c5b84604c5a1bf72c599a974c59019a2c5825014c57fd30dc53eb494c53b428bc50fba8ac5067b7fc4e571b1c4cca2acc4bc0901c4b98e87c4905ef5c45b15b3c43bc065c406c3f6c405f0aac3f04a81c39b87c4c35a0575c3248b03c2d317e5c2a56e5cc26e9b1ec240546fc22b236ac1fd94bec1d10fbdc1cbd369c1b1df49c18e2004c18ac36bc14d8895c11b76cfc11a504dc11499b9c10c93d2c10adb92c10593c9c0e7a473c0e46e0dc0ddf788
  | 7, 30 => 0xcf65523ecf0b2d9ecef74cf6cedaf033ce978d00ce95b829ce87419dce8368cace6b659dce6b0b63ce43ae61cdefb0f9cdd100f8cdb8e0f1cd8357a1cd66305ecd168054cce560caccc52a17cc6ea15ecc67d89bcc5e9a47cc5b0663cc32d0cfcc32a41fcc2a050dcc1d501fcc0b3171cbbcb7cecb9f0c58cb957383cb7d8f0bcb7a0fdfcb76685acb5012d4cb3a78bdcb349801cb071bbecafc3a61cadcbb49ca86cefdca58af00ca546425ca537f57ca363ac9ca04774eca011952c9f3d846c98e47ffc976101fc932e57dc92e315ac92b194cc900de10c8bad4eec88cbe2fc88bdcdec87d6749c87c4895c86aea85c85246a6c81b12f1c7dbd7ccc7a0b93e
  | 7, 31 => 0xd61a4d78d5f89068d5e404bfd5d51448d5b41e40d57f7a4cd555b7f7d5443201d532849fd5220327d5081364d4f26931d4eb7512d4e7262dd4a3bcb0d43a869fd438ecc3d41e742ed41890d1d3ff0dd7d3cbe778d3c5c492d3c51035d3b5450fd3a8e0f7d3a2fce4d37f1829d37d0310d379eceed36befc9d35f5289d2f50777d2d79b92d2d4b27bd2b65212d281ea23d271ba71d257e8b9d24558f5d23c8d64d23889ebd1e84d7ad1d4b423d1cce4d6d1bf0716d1967357d17fd6a4d1793065d16ca0bed1563e9cd10ba971d0f8af51d0eed897d0eb3043d0d31777d0b92cb0d0b2fbe9d07fa50ed008a737cfffa44ecfed907acfdf5c60cfb93b24cfb6afd6
  | 7, 32 => 0xdb94eee6db7af8fbdb4ac3addb49d20bdb43c94ddb3dab48db27b5cbdb24685edb0d76b0dae88803dae3d806dad3c4a1dacbcc35dab95c9dda868036da803c01da6a175ada670b3dda61dd2cda4f6143da1a19abda067d68d9fde2d5d9fa4268d9e0ee8ed9c9671ed9c3afa4d9b59298d9a4f755d9941435d984ba31d982c8fbd95bb36bd91a05bad9137c0cd8ed77f0d8d69c0bd8c624d8d8c3bfbfd89dfb22d8940a09d8179fb7d80abb2ad7dd9946d7d25a00d7c3a15ed7bcbfb8d7b7ad4dd799948dd7899138d7809995d7806269d75e8d0fd74112a8d6f1bbdfd6e7a459d6e2b88bd6d98d7ed6b9fbc8d6b13ff8d6827ea1d654e205d64732f5d631ba0e
  | 7, 33 => 0xe2c0314fe2b7708de2b50a36e2a3a791e29557f5e283c095e2785dd5e27552aee26d9beee221226ae20b1b97e1f74cd8e1f35799e1e4d452e1c1c407e1acba96e19798c9e173acfee1469ddee0ee7d18e0d36f7fe0b7f111e0addcd6e08a5211e07f22d5e05ce993e0500651e04d6edde01f1c9be01ef971dffcb866df6ad04adf604d6adf4f26fbdf38302cdf382235df138139def54073deeb28edde9849e3de8a8201de83f433de586699de53bb01de4dbcd2de49688cde49630fde25f21addde2f58ddc1ad65dd4c907edd076004dd06e3d7dcf66048dced4dafdc8e32f7dc8da6cedc7a461adc46d9ccdc1cc0e6dc15be7adc054a56dbdaf5bcdbd32fe2
  | 7, 34 => 0xe93d90ece93b0ce9e935373ae8e13f4fe8c7fbc5e8b32ee1e881f5cbe8764198e85a7ff3e854581de843e245e8336057e80f76f9e803d04be7f3217ae7deeac6e7baf5ffe7a7b2fee79d5b38e75621b1e73ba6c9e7311744e7253829e71705cde7001d28e6ecc875e6d3c175e69551c9e669c3c7e66072a9e6334511e62b425de626c786e6215d69e5f2c308e5e1b3ece5728106e57251bae56e18dee56c185ee55176fce54f234de54ed277e54e6e14e541dd61e53ca5cfe50cd6afe4b843a0e4a9c7bfe4a63fcce46f7636e46f4b18e437c9cfe3d77857e37f5dabe3764d97e36ea3a8e364a704e3518b52e3412cc1e30df211e2fe9cfee2d452cfe2d32023
  | 7, 35 => 0xefd05fcbefbc7647efaeb364ef95be8def57b8faef502352ef335fc1ef2c4c96eeea3911eec3a4a3eea09446ee985603ee91d2c2ee803053ee459ecdee36c9a5ee343295ee2e8df6ee1ced85ee12c54dedf34286edf00c4cede9b39eedc3c90ced8d83bded7dc820ed53f630ed333564ed2d3eceed19e3bfed105b43ecbae705ec6e369fec489e51ec41d777ec365c0bebe30bfdebc18333ebaed3bfeba52384eb7e1f2aeb7a28aeeb5bbcf8eb584f55eb406b8feb222eefeaed3c19eae7b25feadc87a5eac36ef1ea9e13d3ea8b3a97ea8a96eeea51b237e9eb6b25e9e2bbb1e9d791d3e9b79b0ee9a4ea40e9a376e3e9942c9ce985868ae963f38ee94bd022
  | 7, 36 => 0xf75095bbf73f81a2f6f4ac3ff6f4507cf6b5bc52f68e4a3df66671a5f65218f3f651af0df644b462f61649e1f60f6f16f5e05daef5de2985f5c74da0f5b82fb1f5b4f1e4f58eacb7f55470a7f55337a9f545a6acf542c7dcf4c930adf48d5e3bf43f2e9ef41c0488f4081177f3ee0630f3bb6f76f3a8a818f37209e4f332393ef3305146f2c10465f2afb1f4f280ddebf2386bdff2091ed0f205c88bf1de31ecf1d06b38f1bbfcddf1a6f290f153a027f1411580f11de759f1195156f1167821f0f73096f0ddb18af0d81ed1f0c49457f0ba83bff0b6b375f0b66f51f0857a5ff07b02c5f0799319f071128bf05e0487f05ab396f04f03a7f04df3e5f0296f4d
  | 7, 37 => 0xff640b3dff4da10aff4a5af6ff3d1588ff1f3ecefebb539efea4321afe971ab2fe82066dfe7e7e7afe69f639fe559d87fe554becfe24198cfdf3875ffd93ab53fd56bc3dfcbd4b15fcb0afc1fcaa14ddfc8bca0cfc457a60fc2978a8fc20dd5afbc7748afbc60337fbc1bc8dfb50f6a5fb2be108fb2abd33fae167e4fa7f5a22fa5d4e62fa52cc58fa4e962dfa3bf073fa25ad8bfa034f8af9fb48daf9c5922bf9b38880f9a8b337f989d721f9611aa0f9158fc7f8dbc959f880c6d4f874971ff85feedbf848f742f821a1bdf8037aa5f7f54a0af7e7d309f7c46fa3f7a99bfff7a3d856f782419cf7717167f7712f20f768559bf760f6a9f75ba0adf75b3d8e
  | 7, 38 => 0xffff0634fffd9e4bffd17f63ffc4e429ffb86463ffb3113a
  | 8, 0 => 0x169f5cd9167ebc1d161ad833159b56a6155b0707147be17a14755aa7147387c8141f8fdd13b478a2134220d9133606d9131d3b5412b53745128177ed126ac74e117fcfcb1106cdc71101c9f510eee49c10dfc44d10af5719109989db108cbea2108a8de8108a262d0eb2ba8a0de1f81f0db6ae630db3a33c0d359d660d31a8270d2c2e290cda57470cd4669f0cd29d6b0c5bdf350b8bbf6b0b203b970af1fed609d73f8709d69a710970372307f0d0240790ca2a07852a5a0769545207540f0806d33f740626d89105a02dba04be9b5d0451cc9a0402104d03e572760355f04502f5fddb02c7e1c601c0cf2f019bcd0d0132a60a0122554d011dc73700f26ece
  | 8, 1 => 0x292c0d972900b4f727928aca26dddbc7268e2ccc25e008592563fe192547379b250036df24f1d90e24ba3ed624923197241a19e723fc0e4423d4986c23937e852326239722b3913a2238b79e2232fccd21f40ce021d460ea21a9023c1feb40ca1f505e561f28e87e1eaec2be1dbf2e791da0f8bb1d43fbd41d42c60e1d3ebfa81d22f2e51cc1ea541c91f0b51c8d2d2f1c7f660e1c3bd1d81c02e4e51ad3e37a1a6beff41a28899f1a01f53119b15e6819959b0d1983ef5b19728323196926bf194eea6e194d07b41917953718bc18ae189246be186b8f5c1867ad1418097fbf18035660179ba568178028051773f915174164871703b38d16ff67ae16c885cc
  | 8, 2 => 0x409e34a4408d44063ff1a89f3fd89f2f3fd242ec3f643da43f521ef63eca17bc3eb72f933e22f7d83d9f9c853d9cd9ed3d88f5423d7b1e3a3d41059b3d0bb5b13d084ce73ce83b323c79d3023bcc4b8e3b9517d93a4a87f93a1aa6c237a8b67b376a4f69375c328c36aa15773661bf2536209e1535e8537e35db239335a83339352b3a5934bca48e33e83ed833dbc03533c0c90033ac494933833edf32db8bcc31c32ec331b30d7c315f0dca313507a630b17a1b30a9414830797d6f2f474c872f1583e82ee5f83b2ea7d59d2dbb214e2d6782ad2c8995d12b7a0cc62b5379482b3beed92b384c952ad82ba32a9cb8fe2a339e2929e93d172990644b293de185
  | 8, 3 => 0x55fdc57d55b00d5b555e780a552f3dc75516b86d55119db153e9ff78532b31af52e2f8d752d41b9452c6dafb52652dd552377d0751d26b8151a2f1b551529dc45111b38450c1bb7d50ba5f8b509f8ca34fed6a864fc5f4ae4f4e6d214f01e97c4def43ed4d2e4be94c50a0f34be20cd84bba97004b8b4c2a4b43cfa04b36c4a04b0d46544a93910d49dfd61949c137dd4937a4af490e14d748be36e947e56217479295b94749554c46f3f1d646d9577146cd9c50465f78f845d1eda1452bb7f644ea4890449d41de440fed9243fdcee443cfd02243cc419643a4cbbe436b49e54359614842ed440f42a809fe424b4c7341a234a6414c6349412582f040b9cff8
  | 8, 4 => 0x6d42739e6d16df326ce0bd3b6c96dad26bf88c416bf2d3266be3cd786b3d020a6aeac5db6ad542766a866f276a314b076a20792e6999900369904ec969415288690b8184690b0d3967af13ba67a3692b6722ad006716b4736640f86d6608c4136535248a64ede01564bb1a686430b85d63ff7f4763e033f763d8096f63ce023663716914630363cc621b7fc5620d6f8d61b0ce8d6131850560f5b64260965ffb6091d258608a602b604bbc7e5fecffb25eec2d245ebd6c475d319ff65c0fa18f5bf8a09c5bcd8fcd5b919bb95b7badac5ab5abb15a9a33625a910ab55a448281595bb8d459428c4e57c46348567ab1f4567057c4563d6c9d563a3637560409b2
  | 8, 5 => 0x836cb1a683490ab082fc9636824ebd7681a2fbbd814773118128f3f38124f5e7810644fc80d29a398077f719804dee4d7fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e2a903d7dd7bdf57dc3c7c37db0481d7d57e2b57c42909f7b9abeb87b7c8fb07b4367897af98ef17ae964887ac297f57a5ac63379ff8fe979fc07f67985c0977937382478d7caf178ba6f2e76e1ad9c76b73a477663a7c676374ac775b7bbb075a33707759045d8752fd48174e1c74f749a204b745985b3742c1b037414985b739f2b39735a86ea72f58c2c72675a3b71e3fb2170e422b070d0c125708219686fef2b266f9675c96f653f376f36b6b86f321f156e3ca8b56db5f55b
  | 8, 6 => 0x96f519d996608734964fc4fc9629213695f9626495b97c50958aec45956af0e49492ddb2948431fc94213f909406f9df93a06ffc9353153f93494f8993080b4c92e1305c92bd4609928a057691ffdd07917f8e9791505196913e368f911bcb6190c13cd390970119903af60b8f66a91b8f0950aa8f0252678ea1b5b78e5c135a8e349d828dbf9f568d4f66ca8d452c7b8ca877188c5ba5cf8c0b847c8b9a7c8c8b3625d88ac1d32889941c668969c355895dd9a188a3b6dc8899f1fd8888016887abe57287a84624872633628646d6de861b4d85861a5c8185db428985cf5b4385b3ccb185a3bc0f85823cea857f3777855c728484d2c17584d0ab2d84013fe7
  | 8, 7 => 0xab75d046ab2b8525aac32e09aa7319c3aa6baa8ba99d0106a9536d8da92e1f67a906a98fa8fdcabba8dc75baa888922ba7787976a6ea9da8a5dd0329a5c5513da5938a8ba54e664ba549f6c7a52b97c7a4ae5f18a451de4ea3d3d878a3bebdf8a3ac4ce7a304b735a2729855a1a94993a184c90da0643912a05927dd9f574e1a9ee8568d9e34edaf9df24a1a9de491ff9dd97e959d3b975e9cf9c3bc9cee05e09ca6bdbc9c4dfd449c26fc249c0a3ca09bea8a5f9bca85189b87d20b9b4c7f429b237b579b0132a19a8d182a9a80d3c49a02cdee99d4553f991cda3d98fd6fd798a7fe43989ed4679839f57d97b3be83979476b89790a9e0977c745d97181da9
  | 8, 8 => 0xc5742e9cc5547d17c52d073fc3753fb4c3101f35c242cba7c1522335c0edcc81c08ae272bfeb7902bf942fc8bf75efa6bebd2cbbbe2c3e52bdf9dc12bdb79b24bd95ab3dbd4fdec7bcc844cbbb553d6fbb32f41dbb06d224baa031c9ba322c81b981579cb96ac126b940c30cb8b93da7b800f691b7794bf6b6c414e4b6b375dab5f8321ab5f481dbb5e0fc76b535655eb51da5ecb3ef6d88b3c7f7b0b399a266b25ec8e9b19e29acb158ad0fb14a7c74b0bd8805b0b62913b0316723afe37ca7af99e6ccaf8e44b8af359018af1d0a4eaf0a244eae9fb3e9ae6ff2a8ae5dd3faada97aa9ad70d8e4ad1f9a1cacd99b96acab5189ac272790aba98afbab858806
  | 8, 9 => 0xda5e734ed9f67adfd99ad6ebd992242bd963f390d916e5cfd7fdd228d7c3a15ed753c3f4d749a837d69e5019d676da41d5f72ec6d5be2d13d58f793dd544585fd519e096d5053b33d4c65289d3f99519d3f12e28d304bc80d2c7c583d277431ed271ba71d23eabb7d20f18d0d175aa0ed118e234d111535ad09be3c2cff609b7cf54f589cee4c42bcedaf033ce16f6e3cdef810bcd79adfbcd52d7cdcccd458fcca5cfb7cb884e68cb78c448cb694c08cb41d630ca8c625dc9ad816cc972257ac92fe007c9123a57c90dcec6c8bac5fac88323f1c8357a45c82a4e78c7fd48dcc7abb727c77d5d96c6dc9e7ac66c1ee5c6579413c629c73fc5ca4838c58557c3
  | 8, 10 => 0xf0715766ef2e9b0feee28738eecba126ee9a4055ee18b783edacebaceda087bded6973f8ed03ec8bece124ddeccf062fec85e6b5ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebeba476eb8687baeb6b0ca8eb5881baeb500845eb406b8feb1c83beeacf38b1eace13c6ea5d0618ea36d74ae9f6ba3be9b88a37e9877a69e892c0b4e7baf5ffe78c552be72b167be6eaac2be6a45857e6918e0be68136c5e5856fa9e5563db7e50d18f3e4ee680be3a3bb46e337d007e2a22ed1e286305de27df1c3e1f09bdde183f5d5e042b81ddf1b03fddf0b1436ddf5fcc6ddce86eedd44ebefdbff73e2dbe0235adb747efcdb27b5cbdabcacbbda8a437ada70651b
  | 8, 11 => 0xff89d50dff652815ff257e59fee73185fee14d72feceb7ccfeaa4057fe09dc14fdf7bd66fdf4a2a0fd76da79fd1304b1fcd4c3e5fc453af5fbcfa734fb3c38d9fb1f7172fabb6945faa3a2ccf98cef47f8efc2edf8037aa5f7af6be0f779aaaaf6b00b97f6a010b9f5b49804f542c7dcf4ed8e48f4da989ff4c886ecf46969daf4643038f3f2f90df3c7c4c5f36e4cfcf2dc4118f28c5bebf2084b3af1dccc71f1af9c79f13196a3
  | 9, 0 => 0xf9554771f92dd199eab44034d8af2972c708d5a6c68acfd0c43bc065c0a94172ba47a138b749d50ab158ad0fa0e187958ff96af68302b3d669904ec962a89ff75d017f5144efaef6448b58423ef2c9301957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1200000c8424800000000007080800004000e200003008a90a6080046081038c10008002c80982000004340a2000030a6421260000614c8404c0000001080310380000000000020028a84190601d91001610501000a2a12641800000000000005eca080b20a808000000000001800c29904018076101059004040030a642006000032100200c0000c299001180001853201230000034a29906000036085048c1000c29900518000000514c8201eca000b202808000000000000c000000000000f14c840080400
  | 1 => 0x42100060105028c100000014091000000043012208000aa2a0246080000148404820000029884904000002500e200000008a8044000060105048c100042a8082982000002540220800014070246080000109420800000028084900000000080e2080000086014410000010d008800000028084904001843040a30400000801004000010440038c100000102401000000032480208000000021a202000000000000000000040910000000028122080023060900610000011430480000c421a011820018430412304
  | 2 => 0x14202000000a03882000001aa05100000002048020800000001a2202000180a048c1000c2182011820000000002101000000a01440000001090388000000100071040000002002208000b280080608000000e04882000000000908080000405002000000080014400000008004882000c020a0718200000514c82000000084a1041000000c802880000002028010400000000c8101000000701441000000c9008820008c1020118200006038123040020a8a10a6080000000000020000021a09100000000080e200
  | 3 => 0x1421400000c8400800000029086900800d90588530400004070246080000108038800000021a041040000003812200000000a0244000010440028c10006ca28031820011540040304000006a8244100041504038c10006c10a01182000004500d208000800b0826080065081048c1000208800918200000000c010a000006400440000000140288200000000010800000000100101000040301c6080000002028800000019009100000d821440304000008a18241000001142048040080a2840982000d821406304
  | 4 => 0x8600441000000c10208200000290609040000000081101000000b200400000010c204820000010001104000003550020000000010244100000008038820000000000005000000280e20000230408806080000101038800008aa28011820001a450813040000086212410000010904880000caa002018200000000000040000004024410000180a038c10004c82c86982000000080a208000008610041000001483048000000228051040000035085204000040501c6080006416414c100000298849000000040002200
  | 5 => 0x2304080c6080016416304c100000202091000000002802200003008a98a608000010100880000002126410000000038022080000086210410000001602082000001920910400101400063040000000024210000080a048c1000c421a0318200055150023040020a82014608000010102880000c090a201820000025012200000004a0044000006940414c10006c0aa09182001190588130400000648144100005414048c10000100c05182000000280220800004030246080040500038c10000012a091040000032080200
  | 6 => 0x501c4080000002018810000019080900000004200220000000a401a41000000000384280000012041040010541002304003008280c60800000c140080000ca10a0718200099150123040032882804608000000902080000002280110000000420c8200000008481440000460d5204c10000022804900000000000210a002020b2006080040500028c1000ca21a051820011825441304003286080c60800001090088000082280829820010405905304000004a804400000011420480000c421a09182000004500e208
  | 7 => 0x828044080000000038420000020209102000005010520400000001922000000105410810000002c849020000040006204000000101c4080000041100810000000080084000004100e204000006a90a408000000003840000001aa09100000000008010800000868244080000115214810000018a011020000000812204000000010020000001443048100000000868800000000101100000006080c4080000114204810000000405102000004540220400000002002000000095048810000008007102000000000a100
  | 8 => 0x8480440800001010388200000000040840000042002208000000b20a4080000101028810000000060884000004040620400000030244080000101400810000002803102000000000a108000000301c408000008104881000001aa09102000000008110800000868144080000100100810000000009080000002140e2040000060804410000001620481000000280910200000155002040000042804408000000a0488100000280849020000040412208000000702440800001404348100000000808840000000109108
  | 9 => 0x2182100000000324420000010201102000001040e20400000001022000000105018810000022801102000004100220400000800244080000040028810000018205102000000541220000000a0a08408000010d008810000002c869020000025002208000000021021000000000204000000228031020000025402204000004081440000001090388100000000848800000045481204000002002440800000c1048810000000084080000000180a204000000a8244080000081018810000022a629020000021406204
  | 10 => 0x4081c40800000d50088100000228629020000045440204000008a10a40800001090188100000202071020000041412204000006aa0040800000540488100000102011040000005901204000008080440800000550488100000228209020000025440204000004082440000001140288000000228609020000031406204000002a804408000008004880000002120110400000000c81000000042824408000000030440000001aa82102000004000a208000000b2004080000100028810000022a01104000000000d108
  | 11 => 0x2081440800000c1028800000008001102000004100a204000000011a21000000161048100000082091020000041012204000000a02441000000004344200000200091000000040080208000008080441000001151048100000212091020000032406204000008001c408000010d32481000000a8011020000035441204000008281c40800000c502881000002000710400000058c120400000a010a40800000c5048810000018240104000001040620400000608044080000100048820000020a051020000005412208
  | 12 => 0x8402441000000d500880000001820910400000454c1204000004aa0040800000410088100000128091040000000009100000004a8244000000095104810000002c42902000003040a208000006a9024080000081100810000021a091040000040002208000006a88040800000c9048800000022a64902000002040220000000608244000000148434810000021a051040000020002200000008a0044100000101204810000021a0310200000058c5204000006482440800001000088100000192051000000021440204
  | 13 => 0x20820800000003144100000000050820000000002104000000000c2080000000404410000000086882000000008510400000000802080000000424410000000080082000000000e104000004081c4000000080038800000000004884000004040a208000004081c410000010d00882000001aa011040000020412208000008481c410000010804880000002120910400000414852040000064804400000009541081000001820110000000500c5204000004081441000001080388200000212051040000032402204
  | 14 => 0x828820000000012104000000018220800000003244100000000408820000000041104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x984c1e1202044121007834120c070101a0c05814100a048200a040381802050200c0401
  | 5, 1 => 0x17040582a03068342812
  | 6, 0 => 0x180bc4e10170b4582b150a45027130943a240708c442107040401f0f074381b010683218
  | 6, 1 => 0x1b11430440710c8424209007e3e1e8f07624070e86e391c0983e37100d86a011a0cc6431
  | 6, 2 => 0x1f818a4532914478212813c3e260f9389a012606c3e4b0a128320e0c124903d0f8388e46
  | 6, 3 => 0x12920c05f0a10468332f0d0ba5c0816cb4102c96038571a8c4845121158a00e12040aa54
  | 6, 4 => 0x360c4a26b0e9a8522a348c8621c009a004451499ca26619898ca4112990c662171849432
  | 6, 5 => 0x1316894593c07c44652e9dc0c762f9d4e852398386229011c8e27001038de6e159b4be02
  | 6, 6 => 0x71905a1f2d214e644420b4208316a08e62613205007f309f8887d071f0ea7b3d1e4044f
  | 6, 7 => 0xf838d42634249229037a3cd08e370b91a6d4622d144c3322510014321d0c4f130c40231
  | 6, 8 => 0x19a843ea01818c049f4f1407a514e9b5385d4da68a299010092e983b25d2c953a1992893
  | 6, 9 => 0x129e152a844900ee76340b8f6a753254b097212954833191b5042a3518908013c28d4448
  | 6, 10 => 0x271245eaf57098b02f070dd00ad48a8120ac0700834640a12c1c2b55aa8d62e46838f85f
  | 6, 11 => 0x72dc30b6358705a710809d6ab439acc92635925cb8a32a87d6231499741c6f2e071608e
  | 6, 12 => 0x1319c62945f0f478aa072b4a09b5eaf176ba541e01ca35c98c68a6070e892b8528b4bc86
  | 6, 13 => 0x2580498c53a9709ec41330d2650132a44cc234301606a16abd82313114180a718afd5a4d
  | 6, 14 => 0x4e0959a4f0133020313d83988506587c50726507d686231850a8b264b218e41012c402c6
  | 6, 15 => 0x2614d7c6200861002911344c63d14b4176b50e1012e291c0096426169ed9e10070dd9c26
  | 6, 16 => 0x1336450d862a2cee514a09820146ab0456d7183597e140fb54b0836a341a6d240124024c
  | 6, 17 => 0x161059c580f864a0dc4c8384c42500c588a93036d2cc16588194256d05192c85e9a58e0e
  | 6, 18 => 0xd10d663e32b5c848a0f8eda8d329b743a4f21118a22b1b1f428a201110ea02502208450
  | 6, 19 => 0x20014fb600c012030864103b8c44c9f
  | 7, 0 => 0x46041d2ec3ba21d6ea74ba04ce766099cc49212cdcae41338dc4e1700c8020259b7c4cde
  | 7, 1 => 0x70f402f97c19966f77b199eaf4073cc486934bc9e2f034bbd66e0772cc20e07687c3e0e
  | 7, 2 => 0x813d47ee980944848c7515c03007f07c30240fbfcd00200bf9e0e37ebf0b0247c3edf4fa
  | 7, 3 => 0x248084c148683a190085c2a122d46394020100c220e0e12c192efe8341608fa71895eb03
  | 7, 4 => 0x846421182145c02fb8b0083af28ac52220289b89188c86c48205e888d220957643e1cfe
  | 7, 5 => 0x90c81c71f1807c851e6f450bee98ea7004588a1ddd8262f3ea390300bc236518d40df842
  | 7, 6 => 0x132cc4d23598996a420123244fc7db8cd2f56f3943e017b87c284b3538e2642011a5d81f
  | 7, 7 => 0x734a9d916213acf00e75b94843f7537dbd29940064f266fbae292533490a28c19041668c
  | 7, 8 => 0x74c99ca6998839d90d012ce48ea70379d8e58699a612f974525ab32c0fc0226764b0052b
  | 7, 9 => 0x7b90a2e109b894c6de9b4d44a1c9a1a421339789928fe99434021f86805dc428b25e5110
  | 7, 10 => 0x9789a6a8c14c9a783f16838b93b701704a0120a3274f594c0e7337834e1e826213da02e2
  | 7, 11 => 0x140c28eb073e0852f9609900e329161e7411350132e8011a4b93f0ecf958307b4f44d2f
  | 7, 12 => 0x7596004cc1fce4bf0d293e9bc2671bd52aff293810d0094bf6854300cb5c21f7d4fa84b3
  | 7, 13 => 0xf8740317a49412b038bca4030aa44944d29a3d180202928044c0ea2908d0b3a2008d2ec
  | 7, 14 => 0x214fa34e77bd35cc01a6040854b8bbac20cc8b07c02267f455bf2071266240ea53b21b11
  | 7, 15 => 0x84d483f51214356658a8484a29471c5e2c0e0745db94f463f9c20170109248c13acdd94e
  | 7, 16 => 0x6f48eac341307c044291ca64a108b394d002aac7403248bba803066fc3463541354c4b0d
  | 7, 17 => 0x4309aaf29790381c4273008d28c465304ce9783a1f51700b952aea75805fc7f44009bd24
  | 7, 18 => 0xa92151924783aeb6580f9a6215a8b125c63d8bd42b2fe3487cbe02784921b580e89a4912
  | 7, 19 => 0x922541ce89790a6e69af38cd23724cb6ba69869fc8442130fe4e02ae0984d017507dd8f0
  | 7, 20 => 0x7e5881cfb0faac031388bc9c761133add85027d6610692b07ec0e328436be2d7041a7001
  | 7, 21 => 0x7b87c02020fa56c81d780047f3674399d40e3440c3f63070401c01758fc84637b8743b17
  | 7, 22 => 0x7b231664296805e52634d9a3b43732323b47988068442070981c017d4b08401b2808292a
  | 7, 23 => 0x2c402a80e0738c8002704dcf1032103a8af5b4c343e42b41461a328ea31c1670845df93e
  | 7, 24 => 0x76345c74d8990884420745e40267b3807e0173385eb46008fde0e9830984c1f705520c02
  | 7, 25 => 0xb717eda1f00d99be1f31c92d8fb465ade125463f22a26124a4d242960a26a01a35a9d83f
  | 7, 26 => 0x330c44d70014ed5ce3704767d150083aa2018322272501341a2802b7c58a3321fb782002
  | 7, 27 => 0x100678e51fb69ca26075cc1c420755a49092c00a661444099c7140154ee486815c5e8e3
  | 7, 28 => 0x83804c10bc5ddeb769e80918eabad1518fa009087f701eda9ee8c073d4bd7475806776d
  | 7, 29 => 0x86841291d0a03aed79012303af2751a5f4f7213c1e402afbddee377d07ca3526f56e781f
  | 7, 30 => 0x19458b842833e5d57c1fc6cd2587e49c975634dec8d05213caf43146440a31094dbc0357
  | 7, 31 => 0x425fded7e46434840e133b2c80e0a12e281d7314226f0705f6c61f130403f182f80804cf
  | 7, 32 => 0x7e58dd43fad0dd185100c0c3e013487e5e5f2144e8f4680806d8f2464748551c0099f8fc
  | 7, 33 => 0x760884bd86c501c020825c02f659b81d80200e04d3362e5a20d6746004feb38a21a5242
  | 7, 34 => 0x8300709007e5744c2e4bb984c3d89d2084b3718392f14c11a566022109aa80e12c9ee183
  | 7, 35 => 0x800428eb130b5ca1f0703a961f71e0e96028b0040316463a03f85074b2ce5f88b7c3e10
  | 7, 36 => 0x94c59b45118d4ee40113518033e18c36053680bc1674c0f805ef39922500294284ea8e30
  | 7, 37 => 0x2141e2a014ac302125744a4f0420fe1c053f13435383f0f89a12e6010c2676db5e1a00fe
  | 7, 38 => 0x89b7aec511345312f08a37a7a1f1300b102646092290c75466c93f1fb79ef70bb4504c26
  | 7, 39 => 0xabc89bc1f6f03b1801b444f17642890a297912098038a818403f151f839fa4208239f576
  | 7, 40 => 0x132cdf0f22f00508e26f5c5c6e534de8844280144026934c0c02011fca918e02c005bc1f
  | 7, 41 => 0x743b1d3836f37c04b372445ea0171469cc94730421a8c133e71d13c68feed8493b691980
  | 7, 42 => 0x8983a06696f80652028b2cc02017fcfed8260810a06420112cbefc59bae5d7f1356e4ab3
  | 7, 43 => 0x1303a13528b87e6d7d14852f2feaf009c75600be9c01f9687e14df781a24eef81c36b45f
  | 7, 44 => 0x941f527ae90a00b37f124d2f47055b1f66831e1c0fec138e2313349e2b1144abd5e0ea
  | 7, 45 => 0x463b30677131084d25afbec1d3c0f8040536878089242c283abc0200e3dc72901642f078
  | 7, 46 => 0x1350dc703768064791075aa0eec0fc8e9939b087c021c8cc5804427e07566fcbcbb248f2
  | 7, 47 => 0x8687eb91286bb1d8957e52ef2b3be16166697940eda8c6f3881d2589c35678670b81c163
  | 7, 48 => 0x134bdc1379014afe3dc9b9724e67b38dd4fe083d9e01028c365e102009a74010fbb16626
  | 7, 49 => 0x8a07dda26c545706fe00ce510427180b1a026f808568c352844d039db95bd941352d194b
  | 7, 50 => 0xcab8c4d711338e3e42015644a0e2f87c3a6300c5dca0186b95c6e5811e80486bfbf80252
  | 7, 51 => 0x7e07df92d72381c4e466272261000b7f1ae60fd362e63c212de542cb56b010d211462946
  | 7, 52 => 0x80862b3765eb0138880c8be02cbc9085018b3a07e807bbd8206994bcc28fa333c81c0e
  | 7, 53 => 0x7949336fa00c5f359283404211792664d026af006a458071cc4d9881cb4041d2c45ddef2
  | 7, 54 => 0x15f404e9213b07a692140c4c8c1e909c90d8689b0a8c7c80acce9120fe1a01888d22801
  | 7, 55 => 0xd1c035e014641c420fc00d20e2c426a41f0f899d19c1ed628ce97dc3c84297a89abd8f
  | 7, 56 => 0x460a50d9e27c8d191d00b8c3e587bc8e62e007005d83fceda8531683c34285e914a9c73e
  | 7, 57 => 0x5d1a402f28a009c4f613586cd9f083f0200e9d475663fcdd701c9c014751842a5b96db15
  | 7, 58 => 0xa83821d03213db42e50f9a4038ab89992a3f59e4e9b167345e2d15bea3340020a3822f67
  | 7, 59 => 0x8698c4ef01f8404c3d74899ed96d01fc02eb28899eeeb92b8e91158007c028886ce43e26
  | 7, 60 => 0x2145e0c1f8c45620e6750c4a258cb161fd59923a05b9534ce43e8c86d2c3e1f8368a2e01
  | 7, 61 => 0x443981d1400a5586e901691de020a25420f60f80480028337f461f46100042d730401c1d
  | 7, 62 => 0x19441ef2f8697c1d2534a56a6de343183e0189ba4025c70006f0107009abee3014922e01
  | 7, 63 => 0x213d8b10d7bc51ea5275c49cc01461a1cd17ada320ce01f8a404e0d296084029266a0c3f
  | 7, 64 => 0xea0d392be03b4fa6b75f484950fcbe4802010fc04f0073803e5172231c93b8f93a1e8c
  | 7, 65 => 0x1fc4c05484ac0e2826a96808402a4005b4b30fa107e42ce4b1c2428bdd62c950a5602026
  | 7, 66 => 0xa568c4e4bb8cbf3201108ab2f84b8e276ed48062cf5289081ce7134a44a027bc65d75e
  | 7, 67 => 0x8303828edb7bf9ca400857a4a407f8040401b0898039b0139a0269794b5b4de075b53716
  | 7, 68 => 0x8a54237ab131081cf6743aa7738213f1fb3b70250a3a601476021fd5006def577098292c
  | 7, 69 => 0x4b8987f9a828922fad8bb88d40274e80443f009b277212a87c843013452e4e09dbf35814
  | 7, 70 => 0x2c0fc7f0e611a01cec8a4381c017be16b8ead7144050d7180a114b6f41a1a268c909d6f5
  | 7, 71 => 0xd21a1199359a5619092c1a658260846cd3af9ee923b038c07c025186e687f6b4bb9a3442
  | 7, 72 => 0x8eb9802f7bc0503e1400e55f982186ca1af7d8898046659979f52486a203f24929476066
  | 7, 73 => 0xbb3f0b0b36f0764c10d244e0c0289a70beebd98067f034ab81660e9cace440e743947ede
  | 7, 74 => 0x864a297c7669afa266f38f152d7b1a402104644e06df7947e28847e0087ef6203c804fe
  | 7, 75 => 0x7909821177dbae7d78869e26ae3215adce016f9a5d11489b8084f57029e519c014c5eda8
  | 7, 76 => 0x167320f9400309
  | 8, 0 => 0x76f37201806ef6dbadbee632fbdc43771b42123085b613099d3b74a90b6c26da8044db4
  | 8, 1 => 0xe0ed0848cdbacc0242e06f385b92110b79bb137044dbadf70003bfdd256edbedebc9e48c
  | 8, 2 => 0x7def918027f711c042dd8044dbc7489919bc0fef1d28c2110b7725ddf0c8402df7076e42
  | 8, 3 => 0xdaeea7dc2df09b89c297eee7c01136df6fb5db7078801ddf101c01e070377b47df1787b6
  | 8, 4 => 0xdb70785c5e17178869de38368e01309b77bee0c537529deee83fbbdcc348402070076a01
  | 8, 5 => 0x8009b89b41f83a21c4e023277464a90b73c5dd83a21c4217138114de10b8a8cddefe1a3f
  | 8, 6 => 0x869084c8c0f84167bde26d777c4dec9403c400ee004f0deedb6d29ddca5c0ebdaef9e1c2
  | 8, 7 => 0x216ff76011371485b871f0f7001133c20226213fb79c1df6fb7ee8136e37fb9dcc34028c
  | 8, 8 => 0x8a0044d19211a6ec69bb6ea1a011310b892580a564bc3213ec7fbc214bcd2e0080991801
  | 8, 9 => 0x5990b74261351885b8e010b80e9de6dd18012109802e3de7140226def007e42dd8437776
  | 8, 10 => 0xe14a4040134908d226e2ef38a95e1bd7760e1fed003c100f0f71b4de10b6fbfe26ddf7bf
  | 8, 11 => 0x136eb80e0a36d62946e183b7242dff0b79c2217138842e23a084142170c0201210044cf2
  | 8, 12 => 0xdfeef6e95dd70779b4da6ef8bb6e0f036dbc886dc03ba131a77a42de90b6a6978005c114
  | 8, 13 => 0x13256320171c037dbce200b772900edf86e880705d042dc8404c420a25603b6de6da1bbf
  | 8, 14 => 0xdacfb882659f083eb3daee61a01da9a77c69df2cf78e0700984c3f080991914e171373b9
  | 8, 15 => 0x7038f8226de6ef69bcde4edebb8db109fc1fdff0f6af5dd4361a42da3f8020159807893e
  | 8, 16 => 0xe244377b90170f87be136ef7a26130988401ddee777b8130041d2f75ef36c4292eedc72f
  | 8, 17 => 0xde6eb75c4e209b8bc5210084dbc136ef6ee3136d783c500edde001a30077c267471771ba
  | 8, 18 => 0xdaee229bcde09b77bbddedf7bc1e0909e5c41feeb8801dc0044dc4dd9a781c31fa3003b8
  | 8, 19 => 0x466fdf7bfe28984c019d85389c44ac01d22675cec4dbf216e76d3e86d1803bd216f65fbe
  | 8, 20 => 0x8c80769c4dc7008410084044db77407c4c4280edf89c000f176bb5e03ac3fc200f100376
  | 8, 21 => 0x74ef5e1bc130fdc001214ec1d149d9a519c2130984dc18cedb6e3f7000485bc884504dbd
  | 8, 22 => 0x132304ce313709ea428a70f70f2dfef884b3598061bc2de09b792559ee40295dff09d6eb
  | 8, 23 => 0x38729e18980242e0009ebb4
  | 9, 0 => 0x231188c460984c42462311826461084c8c46231188c461084c42
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 8 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 9 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 10 => checkCutEntry dom_39 roots_39 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 43 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 43 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 282 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 282 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 772 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 772 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 289 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 289 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (26459121857088588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128263__k11_aux

theorem PEqualNP.Outside.V_meta_128263__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26459121857088588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26459121857088588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128263__k11_aux.upper, PEqualNP.Outside.V_meta_128263__k11_aux.lower⟩
